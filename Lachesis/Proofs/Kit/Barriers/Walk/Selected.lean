import Proofs.Kit.Barriers.Walk.Closure

/-! # A selected step, including a guard calculated from the symbolic bank -/

namespace Lachesis.Flow.Barriers.Walk

variable {L : Type} {e : Env Nat L} {s u : State} {r : StepOut L}
    {a : InputsAt} {b : Bank} {ρ : Valuation} {inp : Inputs} {turns : Nat}
    {p : Program} {m : Tick}

theorem retain_holds {pc : Nat} (h : Holds ρ b s)
    (he : ∀ d ∈ (p.sites[pc]?.getD {}).live, u.regs d = s.regs d) :
    Holds ρ (bank (retain p pc b)) u := by
  apply holds_bank
  intro z hz
  obtain ⟨d,hd,hv⟩ := List.mem_filterMap.mp hz
  obtain ⟨v,hb,rfl⟩ := Option.map_eq_some_iff.mp hv
  obtain ⟨n,hn,fit⟩ := h hb
  exact ⟨n,(he _ (by simpa using hd)).trans hn,fit⟩

def Returns (a : InputsAt) (ρ : Valuation) (e : Env Nat L) (inp : Inputs)
    (turns : Nat) (s u : State) :=
  ∀ {g i}, e.code[s.pc]? = some (g,i) → g.eval e s = some true → Data a ρ e inp turns s i u

theorem selected [DecidableEq L] (hc : p.code = e.code.toArray) (hw : inp.window = e.window)
    (h : Holds ρ b s) (hv : Valid e s r u) (hf : u.fault = false)
    (good : Rules.Correct ρ a.rules) (reply : Returns a ρ e inp turns s u)
    (he : select p a inp b s.pc turns = .ok m) :
    observe e inp s = some m.got ∧ u.pc = m.next ∧ Holds ρ m.bank u ∧
      (m.exits → u.pc = p.code.size) := by
  obtain ⟨hf₀,g,i,hi,hfacts⟩ := Warp.stepFacts hv
  simp only [select,hc,List.getElem?_toArray,hi,List.size_toArray] at he
  cases ht : branch b g with
  | none => simp [ht] at he
  | some take =>
    have hg := h.branch e ht
    rw [ht] at he
    cases take with
    | false =>
      cases he
      obtain ⟨_,rfl⟩ := (skip hi hg hf₀).2 _ _ hv
      exact ⟨by simp [observe,hi,hg],rfl,h.adv,by simp⟩
    | true =>
      cases ho : (uses i).bind (fun u => u.checked inp (g,i) (constant inp b)) with
      | none => simp [ho] at he
      | some xs =>
        rw [ho] at he
        cases he
        obtain ⟨v,hu,hu'⟩ := Option.bind_eq_some_iff.mp ho
        have hpc := dest_of_next hu hg (hfacts.pc hf)
        obtain ⟨args,source⟩ := Option.filter_eq_some_iff.mp hu'
        have ok : v.checked inp (g,i) (s.val e) = some xs :=
          Option.filter_eq_some_iff.mpr ⟨observe_eq hw h args,source⟩
        refine ⟨by simpa [observe,hi,hg,hu] using ok,hpc,
          assign_holds hw h good (took hi hg hf₀ hv) (reply hi hg) (hfacts.regs hf),?_⟩
        intro exit
        rw [hc,List.size_toArray,hpc]
        cases i <;> first | rfl | contradiction

end Lachesis.Flow.Barriers.Walk

/-! ## The predicted operands and record cost of any prefix of a symbolic edge -/

namespace Lachesis.Flow.Barriers.Walk

open Exec.Protocol
variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
    {a : InputsAt} {b : Bank} {ρ : Valuation} {inp : Inputs} {turns : Nat}
    {p : Program} {m : Tick} {w : LocalWord} {i j stop fuel : Nat} {xs ys : List Pulse}
    {h : Frame} {last : Bool}

def Admits (x : Tape e rs) (p : Program) (a : InputsAt) (inp : Inputs) (ρ : Valuation)
    (w : LocalWord) (turns i stop : Nat) :=
  ∀ {j xs z}, Segment x inp i j xs → j < stop →
    p.sites[(x.st j).pc]? = some z → z.active →
    Returns a ρ e inp (turns + count w xs) (x.st j) (x.st (j+1))

theorem count_append : count w (xs ++ ys) = count w xs + count w ys := by
  simp [count]

theorem Admits.more (ad : Admits x p a inp ρ w turns i stop) (seg : Segment x inp i j xs) :
    Admits x p a inp ρ w (turns + count w xs) j stop := by
  intro k ys z hs lt h active g i line hg
  simpa only [Nat.add_assoc,count_append] using ad (seg.append hs) lt h active line hg

def Frame.HoldsAt (h : Frame) (ρ : Valuation) (s : State) :=
  s.pc = h.pc ∧ Holds ρ (bank h.kept) s

def Replays (x : Tape e rs) (inp : Inputs) (ρ : Valuation) (i stop bound : Nat)
    (last : Bool) (h : Frame) (xs : List Pulse) :=
  ∃ j, j ≤ stop ∧ j ≤ i + bound ∧
    ((Segment x inp i j xs ∧ h.HoldsAt ρ (x.st j) ∧ (last → h.pc = e.code.length)) ∨
      (j = stop ∧ ¬Exited e (x.st j) ∧ ∃ ys, Segment x inp i j ys ∧ ys <+: xs))

theorem Replays.cons {a b : Nat} (seg : Segment x inp i j xs) (length : j ≤ i + a)
    (h' : Replays x inp ρ j stop b last h ys) :
    Replays x inp ρ i stop (a+b) last h (xs ++ ys) := by
  obtain ⟨k,le,len,right⟩ := h'
  refine ⟨k,le,by omega,?_⟩
  rcases right with ⟨part,next⟩|⟨endp,openAt,zs,part,v,he⟩
  · exact .inl ⟨seg.append part,next⟩
  · exact .inr ⟨endp,openAt,_,seg.append part,v,by rw [List.append_assoc,he]⟩

variable [DecidableEq L]

theorem selected_at (hc : p.code = e.code.toArray) (hp : p.checked) (hw : inp.window = e.window)
    (hb : Holds ρ b (x.st i)) (hl : x.Live stop) (hi : i ≤ stop)
    (good : Rules.Correct ρ a.rules) (ad : Admits x p a inp ρ w turns i stop)
    (ht : advance p a inp (x.st i).pc b turns = .ok m) :
    (stop ≤ i + (p.code.size+1) ∧ Segment x inp i stop [] ∧ ¬Exited e (x.st stop)) ∨
    ∃ k, k ≤ stop ∧ k ≤ i + (p.code.size+1) ∧ Segment x inp i k m.got ∧
      (x.st k).pc = m.next ∧ Holds ρ m.bank (x.st k) ∧ (m.exits → (x.st k).pc = p.code.size) := by
  cases hs : p.sites[(x.st i).pc]? with
  | none => simp [advance,hs] at ht
  | some z =>
    obtain ⟨j,_,sz,seg,eq,_,regs,t⟩ := through (inp := inp) hc hp hl hi hs
    rcases t with ⟨rfl,openAt⟩ | ⟨lt,pc,u,hu,ha⟩
    · exact .inl ⟨by omega,seg,openAt⟩
    have keep : Holds ρ (if z.active then b else bank (retain p z.next b)) (x.st j) := by
      split
      · rw [eq (by assumption)]
        exact hb
      exact retain_holds hb regs
    have hv := x.step (List.getElem?_eq_getElem (lt_of_lt_of_le lt hl.1))
    simp only [advance,hs] at ht
    rw [← pc] at hu ht keep
    have rep : Returns a ρ e inp (turns + count w []) (x.st j) (x.st (j+1)) := ad seg lt hu ha
    simp only [count,List.filter_nil,List.length_nil,Nat.add_zero] at rep
    obtain ⟨ho,h'⟩ := selected hc hw keep hv (hl.earlier lt).2 good rep ht
    exact .inr ⟨j+1,lt,by omega,by simpa using seg.append (Segment.single (lt_of_lt_of_le lt hl.1) ho),h'⟩

theorem bounded (hc : p.code = e.code.toArray) (hp : p.checked) (hw : inp.window = e.window)
    (hb : Holds ρ b (x.st i)) (hl : x.Live stop) (hi : i ≤ stop)
    (good : Rules.Correct ρ a.rules) (ad : Admits x p a inp ρ w turns i stop)
    (ok : replay p a inp w last fuel (x.st i).pc b turns xs = .ok h) :
    Replays x inp ρ i stop (fuel * (p.code.size+1)) last h xs := by
  induction fuel generalizing i b turns xs with
  | zero => contradiction
  | succ n ih =>
    rw [replay] at ok
    split at ok
    · rename_i done
      simp only [Bool.and_eq_true,List.isEmpty_iff,Bool.not_eq_true'] at done
      cases ok
      rw [done.1]
      exact ⟨i,hi,Nat.le_add_right _ _,.inl ⟨.nil _,⟨rfl,retain_holds hb (fun _ _ => rfl)⟩,
        fun he => (Bool.false_ne_true (done.2.symm.trans he)).elim⟩⟩
    rw [Nat.succ_mul,Nat.add_comm (n*_)]
    cases ht : advance p a inp (x.st i).pc b turns with
    | error => simp [ht] at ok
    | ok m =>
      simp only [ht] at ok
      split at ok
      · contradiction
      rename_i same
      have join : m.got ++ xs.drop m.got.length = xs := by simpa using same
      rcases selected_at hc hp hw hb hl hi good ad ht with
        ⟨sz,seg,openAt⟩ | ⟨k,le,sz,seg,pc,hb',exit⟩
      · exact ⟨stop,le_rfl,by omega,.inr ⟨rfl,openAt,[],seg,List.nil_prefix⟩⟩
      split at ok
      · rename_i done
        split at ok
        · rename_i fin
          cases ok
          obtain rfl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp fin).2
          exact ⟨k,le,by omega,.inl ⟨seg,⟨exit done,holds_bank (by simp)⟩,fun _ => by simp [hc]⟩⟩
        contradiction
      have step := ih hb' le (ad.more seg) (xs := xs.drop m.got.length) (by rwa [pc])
      rw [← join]
      exact .cons seg sz step

end Lachesis.Flow.Barriers.Walk

/-! ## Variable-length paths through a finite set of symbolic cuts -/

namespace Lachesis.Flow.Barriers.Walk

open Exec.Protocol

structure Point (K : Type) where
  key : K
  valuation : Valuation
  index : Nat

namespace Refinement

variable {Q K : Type} [DecidableEq Q] {r : Refinement Q K} {p : Program}
    {g : Schedule Q LocalWord Nat} {l : Lane Q}
    {a b : Point K} {h : Frame} {v : Frame}
    {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs} {stop i : Nat}
    {xs : List Pulse}

def Legal (r : Refinement Q K) (a b : Point K) : Prop :=
  let s := r.change a.key b.key
  b.key ∈ r.next a.key ∧ a.index + s.delta = b.index ∧
    Rules.Correct a.valuation s.inputs.rules ∧
    ∀ n, s.allow n → (s.bind n).eval a.valuation = b.valuation n

def Answers (r : Refinement Q K) (p : Program) (l : Lane Q) (x : Tape e rs) (stop : Nat)
    (a b : Point K) :=
  ∀ {j xs z t}, Segment x l.inp 0 j xs → j < stop →
    p.sites[(x.st j).pc]? = some z → z.active → count r.word xs = a.index + t →
    Returns (r.change a.key b.key).inputs a.valuation e l.inp t (x.st j) (x.st (j+1))

def project (r : Refinement Q K) (a : Point K) := r.label a.key

variable [DecidableEq L]

theorem one (hc : p.code = e.code.toArray) (hp : p.checked) (hw : l.inp.window = e.window)
    (hl : x.Live stop) (hi : i ≤ stop) (seg : Segment x l.inp 0 i xs)
    (turn : count r.word xs = a.index) (hh : h.HoldsAt a.valuation (x.st i))
    (valid : r.Legal a b) (data : r.Answers p l x stop a b)
    (ok : r.go p g l a.key h b.key = .ok v) :
    let ps := r.expected g l a.key b.key
    count r.word (xs ++ ps) = b.index ∧
      Replays x l.inp b.valuation i stop ((e.code.length+1)*(e.code.length+1))
        (l.last (r.project b)) v ps := by
  let s := r.change a.key b.key
  let ps := r.expected g l a.key b.key
  obtain ⟨_,offset,rules,bind⟩ := valid
  have ad : Admits x p s.inputs l.inp a.valuation r.word 0 i stop := by
    intro j ys z part lt hit active g k line hg
    apply data (seg.append part) lt hit active _ line hg
    rw [count_append,turn,Nat.zero_add]
  change (if count r.word ps = s.delta then
    (replay p s.inputs l.inp r.word (l.last (r.project b)) (p.code.size+1) h.pc (bank h.kept) 0 ps).map s.move
    else Except.error (.unmatched h.pc ps [])) = .ok v at ok
  split at ok
  · rename_i eq
    refine ⟨by rw [count_append,turn]; exact (congrArg (a.index+·) eq).trans offset,?_⟩
    cases ht : replay p s.inputs l.inp r.word (l.last (r.project b)) (p.code.size+1) h.pc (bank h.kept) 0 ps with
    | error => simp [ht,Except.map] at ok
    | ok u =>
      rw [ht] at ok
      cases ok
      rw [←hh.1] at ht
      obtain ⟨j,le,sz,next⟩ := bounded hc hp hw hh.2 hl hi rules ad ht
      refine ⟨j,le,by simpa [hc] using sz,?_⟩
      rcases next with ⟨part,⟨pc,kept⟩,finish⟩|early
      · exact .inl ⟨part,⟨pc,Shift.transfer (s := s) bind kept⟩,finish⟩
      exact .inr early
  contradiction

def TraceBound (x : Tape e rs) (inp : Inputs) (i stop cost : Nat) (ps : List Pulse) :=
  stop ≤ i + cost ∧ ∃ ys, Segment x inp i stop ys ∧ ys <+: ps ∧
    (Exited e (x.st stop) → ys = ps)

theorem across [DecidableEq K] {n : Nat} {as : List (Point K)}
    (hc : p.code = e.code.toArray) (hp : p.checked) (hw : l.inp.window = e.window)
    (hl : x.Live stop) (hh : h.HoldsAt a.valuation e.start) (zero : a.index = 0)
    (first : l.last (r.project a) = false) (check : r.check (r.go p g l) n a.key h)
    (valid : (a::as).IsChain r.Legal)
    (data : (a::as).IsChain (r.Answers p l x stop))
    (finish : l.last (r.project (as.getLastD a))) :
    Transcript x l.inp 0 stop (l.operands g (r.project a) (as.map r.project)) ∧
      stop ≤ as.length * ((e.code.length+1)*(e.code.length+1)) := by
  obtain ⟨T,start,next⟩ := certificate check
  let cost := (e.code.length+1)*(e.code.length+1)
  suffices all : ∀ (as : List (Point K)) (a : Point K) (h : Frame) i xs, (a.key,h) ∈ T → i ≤ stop →
      Segment x l.inp 0 i xs → count r.word xs = a.index → h.HoldsAt a.valuation (x.st i) →
      (l.last (r.project a) → h.pc = e.code.length) →
      (a::as).IsChain r.Legal → (a::as).IsChain (r.Answers p l x stop) →
      l.last (r.project (as.getLastD a)) →
      TraceBound x l.inp i stop (as.length * cost) (l.operands g (r.project a) (as.map r.project)) by
    obtain ⟨sz,part⟩ := all as a h 0 [] start (Nat.zero_le _) (.nil _) zero.symm (x.start.symm ▸ hh)
      (fun he => (Bool.false_ne_true (first.symm.trans he)).elim) valid data finish
    exact ⟨fun _ => part,by simpa using sz⟩
  intro as
  induction as with
  | nil =>
    intro a h i xs _ le _ _ atI endp _ _ finish
    have pc := atI.1.trans (endp finish)
    have eq : i = stop := le.eq_or_lt.resolve_right fun lt => by
      have hv := x.step (List.getElem?_eq_getElem (lt_of_lt_of_le lt hl.1))
      simp [Valid,pc] at hv
    subst i
    exact ⟨Nat.le_add_right _ _,[],.nil _,List.nil_prefix,fun _ => rfl⟩
  | cons b as ih =>
    intro a h i xs mem le seg turn atI _ path replies finish
    obtain ⟨legal,tail⟩ := List.isChain_cons_cons.mp path
    obtain ⟨rep,rem⟩ := List.isChain_cons_cons.mp replies
    obtain ⟨u,found,ok⟩ := next _ _ mem _ legal.1
    obtain ⟨used,j,hj,bound,step⟩ := one hc hp hw hl le seg turn atI legal rep ok
    change j ≤ i + cost at bound
    simp only [List.map_cons,Lane.operands,List.length_cons,Nat.succ_mul]
    rcases step with ⟨part,atJ,endp⟩ | ⟨rfl,openAt,ys,part,v,eq⟩
    · have last : l.last (r.project (as.getLastD b)) := by
        cases as <;> simpa [List.getLastD] using finish
      obtain ⟨sz,ys,suffix,⟨v,eq⟩,full⟩ := ih b u j _ found hj (seg.append part) used atJ endp tail rem last
      refine ⟨by omega,_,part.append suffix,⟨v,?_⟩,?_⟩
      · rw [List.append_assoc,eq]; rfl
      · intro exit
        rw [full exit]; rfl
    exact ⟨by omega,ys,part,⟨v ++ _,by rw [← List.append_assoc,eq]; rfl⟩,fun exit => (openAt exit).elim⟩

end Refinement

end Lachesis.Flow.Barriers.Walk
