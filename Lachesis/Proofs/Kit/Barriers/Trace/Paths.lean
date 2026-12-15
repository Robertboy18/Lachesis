import Proofs.Kit.Barriers.Trace.Independent

/-!
# Replay before any assumption about work or results

The chosen guard is the outcome on the actual tape. A step needing
no supplied guard keeps both checks for the rest of its stretch.
Only a directed step spends the chosen answer, then starts again
from a member of the closed set. Induct on the actual tape length.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {Q R L : Type} {p : Program} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {stop i fuel : Nat} {l : Lane Q} {a : Schedule R LocalWord Nat} {keep : LocalWord → Bool}
  {q : Q} {bank : Bank} {ρ : Valuation} {c : Cursor R} {states : List (Point R)}

private theorem same {pc} (hn : ¬directs p pc) (inp : Inputs) (bank : Bank) (b b' : Bool) :
    tick p inp (fun _ => some b) pc bank = tick p inp (fun _ => some b') pc bank := by
  cases hs : p.sites[pc]? with
  | none => simp [tick,hs]
  | some z =>
    cases hu : p.sites[z.next]? with
    | none => simp [tick,hs,execute,hu]
    | some u =>
      simp only [directs,hs,Option.getD_some,hu] at hn
      rcases he : p.code[z.next]? with _|⟨g,ins⟩ <;> simp [tick,hs,execute,hu,he,hn]

theorem actual_choice [DecidableEq L] (ans : l.Answers p x stop) (hi : i < stop) (hl : x.Live stop) :
    ∃ b, Steered p e l.inp (fun _ => some b) (x.st i) (x.st (i+1)) := by
  have hv := x.step (List.getElem?_eq_getElem (lt_of_lt_of_le hi hl.1))
  obtain ⟨_,g,j,hg,_⟩ := Warp.stepFacts hv
  unfold Valid at hv
  rw [hg] at hv
  obtain ⟨b,hb⟩ : ∃ b, g.eval e (x.st i) = some b := by
    rcases post_of_step hv with ⟨h,_⟩ | ⟨h,_⟩ <;> exact ⟨_,h⟩
  refine ⟨b,?_⟩
  intro guard ins z h hit act
  rw [hg] at h
  cases h
  exact ⟨fun _ _ he => he ▸ hb,ans hi hg hit act⟩

namespace Lane

def Rejoins (states : List (Point R)) : Except Error (Option (Point R)) → Prop
  | .error _ => False
  | .ok none => True
  | .ok (some y) => y ∈ states

variable [DecidableEq R]

private theorem next_check (stable : l.stable a keep p q states) {z} (hz : z ∈ states)
    (b : Bool) : Rejoins states (l.turn a keep p z b) := by
  simp only [Lane.stable,Bool.and_eq_true,List.all_eq_true] at stable
  have h := stable.2 z hz b (by cases b <;> simp)
  cases he : l.turn a keep p z b with
  | error => simp [he] at h
  | ok u =>
    cases u
    · simp [Rejoins]
    · simpa [he,Rejoins] using h

variable [DecidableEq L]
  (hc : p.code = e.code.toArray) (hp : p.checked) (hw : l.inp.window = e.window)
  (hl : x.Live stop) (ans : l.Answers p x stop)

include hc hp hw hl ans

theorem along {i fuel : Nat} {bank : Bank} {c : Cursor R} (stable : l.stable a keep p q states)
    (hi : i ≤ stop) (hb : Holds ρ bank (x.st i))
    (both : ∀ b, Rejoins states (l.fork a keep p b fuel (x.st i).pc bank c)) :
    ∃ ps u, Segment x l.inp i stop ps ∧ a.Path c.1 u ∧
      ps.filter (selected keep) <+: c.2 ++ project u l.role l.seats := by
  cases fuel with
  | zero => have e := both true; rw [fork] at e; contradiction
  | succ n =>
    simp only [fork] at both
    cases hs : p.sites[(x.st i).pc]? with
    | none => have h := both false; simp [tick,hs,Rejoins] at h
    | some z =>
      rcases focus hc hp hw hb hl hi hs with ⟨part,_⟩ | ⟨j,le,lt,_,_,step⟩
      · exact ⟨[],[],part,.stop _,List.nil_prefix⟩
      obtain ⟨b,dir⟩ := actual_choice ans lt hl
      have thisStep := both b
      cases ht : tick p l.inp (fun _ => some b) (x.st i).pc bank with
      | error => simp [ht,Rejoins] at thisStep
      | ok m =>
        obtain ⟨seg,pc,next,ends⟩ := step dir ht
        cases hu : l.consume a (x.st i).pc c (m.got.filter (selected keep)) with
        | error => simp [ht,hu,Rejoins] at thisStep
        | ok v =>
          simp only [ht,hu] at thisStep
          suffices rest : ∃ ps u, Segment x l.inp (j+1) stop ps ∧ a.Path v.1 u ∧
              ps.filter (selected keep) <+: v.2 ++ project u l.role l.seats by
            obtain ⟨ps,u,more,path,ys,eq⟩ := rest
            obtain ⟨zs,whole,cover⟩ := extend hu path
            refine ⟨_,zs,seg.append more,whole,ys,?_⟩
            rw [cover,← eq]
            simp [List.append_assoc]
          by_cases exit : m.exits
          · have eq : j+1 = stop := (Nat.succ_le_of_lt lt).eq_or_lt.resolve_right fun more => by
              have hv := x.step (List.getElem?_eq_getElem (lt_of_lt_of_le more hl.1))
              simp [Valid,ends exit,hc] at hv
            rw [eq]
            exact ⟨[],[],.nil _,.stop _,List.nil_prefix⟩
          by_cases split : directs p (x.st i).pc
          · have mem : (checkpoint p m.next m.bank,v) ∈ states := by
              simpa only [exit,Bool.false_eq_true,ite_false,split,ite_true,Rejoins] using thisStep
            have again := next_check stable mem
            simp only [turn,checkpoint] at again
            apply along stable (i := j+1) (fuel := p.code.size+1) lt
              (checkpoint_holds next (fun _ _ => rfl) (pc := m.next))
            rw [pc]
            exact again
          · apply along stable (i := j+1) (fuel := n) lt next
            intro b'
            have sameStep := (same split l.inp bank b' b).trans ht
            rw [pc]
            simpa only [sameStep,hu,exit,Bool.false_eq_true,split,ite_false] using both b'
termination_by stop - i

omit hc hp hw hl ans [DecidableEq R] [DecidableEq L] in
theorem projected (v : EventList) : signals (project v l.role l.seats) =
    project v l.role l.seats := by
  induction v with
  | nil => rfl
  | cons x v ih =>
    simp only [project,List.flatMap_cons,signals,List.filter_append] at ih ⊢
    rw [ih]
    cases x.action <;> by_cases he : x.role = l.role <;> simp [he]

omit hc hp hw hl ans [DecidableEq R] [DecidableEq L] in
private theorem first_edge {v : EventList} (path : a.Path (opening a).2 v) :
    a.Path a.start ((opening a).1 ++ v) := by
  unfold opening at path ⊢
  cases he : (a.out a.start).head? with
  | none => simpa [he] using path
  | some e =>
    exact .more (List.mem_of_mem_head? he) (by simpa [he] using path)

omit hc hp hw hl ans [DecidableEq R] [DecidableEq L] in
private theorem erase (keep : LocalWord → Bool) (ps : List Pulse) :
    signals (ps.filter (selected keep)) = (signals ps).filter (selected keep) := by
  simp [signals,List.filter_filter,Bool.and_comm]

theorem unrestricted (ok : l.free a keep p q fuel) (seed : Arrives (fun _ => 0) e.start l.start) :
    ∃ ps u, Segment x l.inp 0 stop ps ∧ a.Path a.start u ∧ (opening a).1 <+: u ∧
      (signals ps).filter (selected keep) <+: project u l.role l.seats ∧
      ∃ tail, signals tail = tail ∧
        ps.filter (selected keep) <+: (l.first a q).2.2 ++ tail := by
  unfold free at ok
  cases he : l.explore a keep p q fuel with
  | error => simp [he] at ok
  | ok states =>
    simp only [he,Bool.and_eq_true,beq_iff_eq] at ok
    have mem : l.first a q ∈ states := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.2).1
    obtain ⟨pc,initial⟩ := seed
    rw [← x.start] at pc initial
    have both := next_check ok.2 mem
    change ∀ b, Rejoins states (l.fork a keep p b (p.code.size+1) l.start.pc l.start.resume
      (l.first a q).2) at both
    rw [← pc] at both
    obtain ⟨ps,u,seg,path,part⟩ := along hc hp hw hl ans ok.2 (Nat.zero_le _) initial both
    refine ⟨ps,_,seg,first_edge path,⟨u,rfl⟩,?_,_,projected u,part⟩
    obtain ⟨ys,eq⟩ := part
    have h := congrArg signals eq
    rw [show ∀ x y, signals (x ++ y) = signals x ++ signals y from fun x y => List.filter_append _ _,
      erase,show ∀ x y, signals (x ++ y) = signals x ++ signals y from fun x y => List.filter_append _ _,
      ok.1,projected] at h
    exact ⟨signals ys,h.trans List.flatMap_append.symm⟩

end Lane

end Lachesis.Flow.Barriers

/-!
## Check the reduced stream on the same program and rows

The ordinary replay and this check share one compilation. No supplied
cut list or choice of routes appears in the prefix theorem here.
-/

namespace Lachesis.Flow.Barriers.Factor

open Exec.Protocol Front

variable {Q R : Type} [DecidableEq Q] [DecidableEq R]
  (f : Factor Q R) (s : Description Q) (b : Budget)

def extra (test : Schedule R LocalWord Nat → List R → Bool) (p : Program) (g : Schedule Q LocalWord Nat) (states : List Q) : Bool :=
  let a := f.graph g states
  f.check g states b.phases && test a (states.map f.state) &&
    s.crew.lanes.all fun l => l.free a f.keep p s.sketch.start b.lane

structure Free (d : KDecoded) (g : Schedule Q LocalWord Nat) (a : Schedule R LocalWord Nat) : Prop
    extends f.Projects g a where
  lanes : ∃ fuel p n, compile s.control d.body fuel = some p ∧ broadcasts d p ∧
    ∀ l ∈ s.crew.lanes, l.free a f.keep p s.sketch.start n

variable {f s b} {g : Schedule Q LocalWord Nat} {a : Schedule R LocalWord Nat} {d : KDecoded}

theorem recognized {test} (ok : s.check b d (f.extra s b test)) :
    ∃ g, s.Evidence d g ∧ ∃ a, f.Free s d g a ∧ ∃ states, test a states := by
  obtain ⟨p,rows,hp,_,broadcast,ok,ready⟩ := s.selects ok
  simp only [extra,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨_,ready,_,⟨sound ok.1.1,_,p,_,hp,broadcast,ok.2⟩,_,ok.1.2⟩

/-- The lane's actual observations, including the position of every
initialization, occur in its checked first edge and a suffix containing
only posts and waits. -/
def Entered {L : Type} {e : Env Nat L} {rs : List (StepOut L)} (l : Lane Q) (q : Q)
    (a : Schedule R LocalWord Nat) (use : LocalWord → Bool) (x : Tape e rs) (stop : Nat) :=
  ∃ ps, Segment x l.inp 0 stop ps ∧
    ∃ tail, signals tail = tail ∧ ps.filter (selected use) <+: (l.first a q).2.2 ++ tail

omit [DecidableEq Q] in
theorem Free.stream {L : Type} [DecidableEq L] {e : Env Nat L} {rs : List (StepOut L)}
    {x : Tape e rs} {stop : Nat} {l : Lane Q}
    (h : f.Free s d g a) (member : l ∈ s.crew.lanes)
    (hc : e.code = d.body) (live : x.Live stop) (window : l.inp.window = e.window)
    (seed : Arrives (fun _ => 0) e.start l.start)
    (ans : ∀ p, broadcasts d p → l.Answers p x stop) :
    ∃ u, a.Path a.start u ∧ (opening a).1 <+: u ∧
      Entered l s.sketch.start a f.keep x stop ∧
      Observed ((contacts x l.inp 0 stop).filter (selected f.keep ∘ Prod.snd))
        (project u l.role l.seats) := by
  obtain ⟨_,p,_,he,bc,all⟩ := h.lanes
  obtain ⟨code,valid,_⟩ := program he
  obtain ⟨ps,u,seg,path,first,proj,tail⟩ := Lane.unrestricted (hc.symm ▸ code) valid window live
    (ans p bc) (all l member) seed
  obtain ⟨eq,order,pair⟩ := seg.contacts_ok
  refine ⟨u,path,first,⟨ps,seg,tail⟩,?_,order.sublist List.filter_sublist,pair.filter _⟩
  rw [← List.filter_map,eq]
  exact proj

end Lachesis.Flow.Barriers.Factor
