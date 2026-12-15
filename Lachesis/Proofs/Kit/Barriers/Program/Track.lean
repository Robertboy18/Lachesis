import Proofs.Kit.Barriers.Description

/-!
# What a successful replay proves on a tape

An edge either consumes exactly its projection and establishes the next
cut, or describes the entire remaining live prefix. This alternative
does not require an exit after a blocked instruction.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs} {inp : Inputs}
  {i stop left fuel : Nat} {p : Program} {route : Route} {last : Bool} {h u : Head}
  {xs ys : List Pulse} {ρ : Valuation} {b : Bank}

def Arrives (ρ : Valuation) (s : State) (h : Head) :=
  s.pc = h.pc ∧ Holds ρ h.resume s

def Tracks (x : Tape e rs) (inp : Inputs) (ρ : Valuation) (i stop : Nat) (last : Bool)
    (h : Head) (xs : List Pulse) : Prop :=
  (∃ j, j ≤ stop ∧ Segment x inp i j xs ∧ Arrives ρ (x.st j) h ∧ (last → h.pc = e.code.length)) ∨
  (¬Exited e (x.st stop) ∧ ∃ ys, Segment x inp i stop ys ∧ ys <+: xs)

theorem Tracks.cons {j} (seg : Segment x inp i j xs)
    (t : Tracks x inp ρ j stop last h ys) : Tracks x inp ρ i stop last h (xs ++ ys) := by
  rcases t with ⟨k,le,hs,endp⟩ | ⟨openAt,zs,hs,v,eq⟩
  · exact .inl ⟨k,le,seg.append hs,endp⟩
  exact .inr ⟨openAt,_,seg.append hs,v,by rw [List.append_assoc,eq]⟩

variable [DecidableEq L]

theorem tracks (hc : p.code = e.code.toArray) (hp : p.checked) (hw : inp.window = e.window)
    (hl : x.Live stop) (hi : i ≤ stop) (hb : Holds ρ b (x.st i))
    (dir : Guides x inp p route last left i stop)
    (ok : scanAux p inp route last fuel (x.st i).pc b left = .ok (u,xs)) :
    Tracks x inp ρ i stop last u xs := by
  induction fuel generalizing i b left u xs with
  | zero => contradiction
  | succ fuel ih =>
    rw [scanAux] at ok
    split at ok
    · rename_i done
      cases ok
      exact .inl ⟨i,hi,.nil _,⟨rfl,checkpoint_holds hb (fun _ _ => rfl)⟩,
        fun h => by simp [h] at done⟩
    rename_i more
    have openEdge : last ∨ 0 < left := by
      cases last with
      | true => exact .inl rfl
      | false => exact .inr (Nat.pos_of_ne_zero (by simpa using more))
    cases ht : tick p inp route (x.st i).pc b with
    | error => simp [ht] at ok
    | ok m =>
      simp only [ht] at ok
      rcases tick_ok hc hp hw hb hl hi (fun seg lt => dir seg lt openEdge) ht with
        ⟨cut,openAt⟩ | ⟨k,le,seg,pc,hb',exit⟩
      · exact .inr ⟨openAt,[],cut,List.nil_prefix⟩
      split at ok
      · rename_i stopNow
        split at ok
        · cases ok
          exact .inl ⟨k,le,seg,⟨exit stopNow,resume_holds (by simp)⟩,fun _ => by simp [hc]⟩
        contradiction
      cases hr : scanAux p inp route last fuel m.next m.bank (left - (signals m.got).length) with
      | error => simp [hr] at ok
      | ok pair =>
        obtain ⟨v,tail⟩ := pair
        rw [hr] at ok
        cases ok
        apply Tracks.cons seg
        exact ih le hb' (dir.tail seg) (by rwa [pc])

omit [DecidableEq L] in
theorem run_scan (ok : run p inp route last h xs ys = .ok u) :
    scan p inp route last h ys.length = .ok (u,xs) ∧ signals xs = ys := by
  unfold run at ok
  cases he : scan p inp route last h ys.length with
  | error => simp [he] at ok
  | ok pair =>
    obtain ⟨v,got⟩ := pair
    simp only [he] at ok
    split at ok
    · rename_i h'
      simp only [Bool.and_eq_true,beq_iff_eq] at h'
      obtain ⟨rfl,rfl⟩ := h'
      cases ok
      exact ⟨rfl,rfl⟩
    contradiction

theorem run_tracks (hc : p.code = e.code.toArray) (hp : p.checked) (hw : inp.window = e.window)
    (hl : x.Live stop) (hi : i ≤ stop) (hb : Arrives ρ (x.st i) h)
    (dir : Guides x inp p route last ys.length i stop)
    (ok : run p inp route last h xs ys = .ok u) :
    Tracks x inp ρ i stop last u xs ∧ signals xs = ys := by
  obtain ⟨he,eq⟩ := run_scan ok
  exact ⟨tracks hc hp hw hl hi hb.2 dir (by rw [hb.1]; exact he),eq⟩

end Lachesis.Flow.Barriers

/-!
## From a list of cuts to a thread's actual projected trace

The program supplies only the next cuts, branch and external-reply
facts. No absolute stamp, rank, or observation list is an input.
-/

namespace Lachesis

open Exec.Protocol Flow.Barriers

namespace Exec.Protocol.Schedule

variable {Q : Type} [DecidableEq Q] (g : Schedule Q LocalWord Nat)

def between (q r : Q) : EventList :=
  (((g.out q).map Prod.swap).lookup r).getD []

theorem chosen {q r : Q} (h : r ∈ (g.out q).map Prod.snd) : (g.between q r,r) ∈ g.out q := by
  unfold between
  generalize g.out q = rows at *
  induction rows with
  | nil => contradiction
  | cons row rows ih =>
    obtain ⟨l,s⟩ := row
    by_cases he : s = r
    · simp [he]
    have hb : (r == s) = false := by simpa using Ne.symm he
    have ht : r ∈ rows.map Prod.snd := (List.mem_cons.mp h).resolve_left (Ne.symm he)
    exact List.mem_cons_of_mem _ (by simpa [List.lookup,hb] using ih ht)

def expand : Q → List Q → EventList
  | _,[] => []
  | q,r :: cs => g.between q r ++ expand r cs

theorem expand_path {q : Q} {cs : List Q}
    (h : (q::cs).IsChain (fun a b => b ∈ (g.out a).map Prod.snd)) :
    g.Path q (g.expand q cs) := by
  induction cs generalizing q with
  | nil => exact .stop _
  | cons r cs ih =>
    obtain ⟨hr,hrest⟩ := List.isChain_cons_cons.mp h
    exact .more (g.chosen hr) (ih hrest)

end Exec.Protocol.Schedule

namespace Flow.Barriers

open Front

variable {Q L : Type} [DecidableEq Q] {e : Env Nat L} {rs : List (StepOut L)} {s : Description Q}
  {g : Schedule Q LocalWord Nat} {d : KDecoded} {p : Program} {stop : Nat}
  {l : Lane Q} {x : Tape e rs} {q : Q} {cs : List Q}

theorem Description.Evidence.visits (h : s.Evidence d g) (seen : s.sketch.Reaches q)
    (path : (q::cs).IsChain fun a b => b ∈ s.sketch.next a) :
    (q::cs).IsChain fun a b => b ∈ (g.out a).map Prod.snd := by
  induction cs generalizing q with
  | nil => exact .singleton _
  | cons r cs ih =>
    obtain ⟨hr,rest⟩ := List.isChain_cons_cons.mp path
    exact List.isChain_cons_cons.mpr ⟨by rw [h.controls q seen]; exact hr, ih (.step seen hr) rest⟩

namespace Lane

/-- A direction only applies between this lane's cuts. These are
identified by the number of sends and waits already observed. -/
def Directions (l : Lane Q) (g : Schedule Q LocalWord Nat)
    (x : Tape e rs) (stop : Nat) : Q → List Q → Nat → Prop
  | _,[],_ => True
  | q,r :: cs,used =>
    let len := (project (g.between q r) l.role l.seats).length
    (∃ route ∈ l.routes q r, ∀ {j xs}, Segment x l.inp 0 j xs → j < stop →
      used ≤ (signals xs).length → (l.last r ∨ (signals xs).length < used + len) →
        ∀ {guard i a}, e.code[(x.st j).pc]? = some (guard,i) → route (x.st j).pc = some a →
          guard.eval e (x.st j) = some a) ∧
    l.Directions g x stop r cs (used + len)

/-- All external replies required by the operand transfer in this lane. -/
def Answers (l : Lane Q) (p : Program) (x : Tape e rs) (stop : Nat) : Prop :=
  ∀ {j guard i z}, j < stop → e.code[(x.st j).pc]? = some (guard,i) → p.sites[(x.st j).pc]? = some z →
    z.active → guard.eval e (x.st j) = some true → Reply e l.inp (x.st j) i (x.st (j+1))

def operands (l : Lane Q) (g : Schedule Q LocalWord Nat) : Q → List Q → List Pulse
  | _,[] => []
  | q,r :: cs =>
    l.insertInits q (project (g.between q r) l.role l.seats) ++ l.operands g r cs

theorem erased (h : l.Mirrors p g)
    (path : (g.start::cs).IsChain fun a b => b ∈ (g.out a).map Prod.snd) :
    signals (l.operands g g.start cs) = project (g.expand g.start cs) l.role l.seats := by
  obtain ⟨S,init,mirror⟩ := h
  suffices all : ∀ cs q h, (q,h) ∈ S →
      (q::cs).IsChain (fun a b => b ∈ (g.out a).map Prod.snd) →
      signals (l.operands g q cs) = project (g.expand q cs) l.role l.seats from
    all cs _ _ init path
  intro cs
  induction cs with
  | nil => intros; rfl
  | cons r cs ih =>
    intro q h mem path
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp path
    obtain ⟨ne,step⟩ := mirror _ _ mem _ _ (g.chosen edge)
    obtain ⟨route,here⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨v,hv,ok⟩ := step route here
    rw [operands,Schedule.expand,show ∀ x y, signals (x ++ y) = signals x ++ signals y from
      fun x y => List.filter_append _ _,(run_scan ok).2,ih r v hv rest]
    simp [project]

variable [DecidableEq L]

theorem actual (h : l.Mirrors p g) (hc : p.code = e.code.toArray) (hp : p.checked)
    (hw : l.inp.window = e.window) (hl : x.Live stop)
    (start : l.last g.start = false) (hb : Arrives (fun _ => 0) e.start l.start)
    (path : (g.start::cs).IsChain fun a b => b ∈ (g.out a).map Prod.snd)
    (endp : l.last (cs.getLastD g.start)) (dir : l.Directions g x stop g.start cs 0)
    (ans : l.Answers p x stop) :
    Transcript x l.inp 0 stop (l.operands g g.start cs) := by
  intro _
  obtain ⟨S,hs,mirror⟩ := h
  suffices all : ∀ cs q h i xs, (q,h) ∈ S → i ≤ stop → Segment x l.inp 0 i xs →
      Arrives (fun _ => 0) (x.st i) h → (l.last q → h.pc = e.code.length) →
      (q::cs).IsChain (fun a b => b ∈ (g.out a).map Prod.snd) → l.last (cs.getLastD q) →
      l.Directions g x stop q cs (signals xs).length →
      ∃ ys, Segment x l.inp i stop ys ∧ ys <+: l.operands g q cs ∧
        (Exited e (x.st stop) → ys = l.operands g q cs) from
    all cs _ _ 0 [] hs (Nat.zero_le _) (.nil _) (x.start.symm ▸ hb)
      (fun h => (Bool.false_ne_true (start.symm.trans h)).elim) path endp dir
  intro cs
  induction cs with
  | nil =>
    intro q h i xs _ le _ hb ht _ endp _
    have pc := hb.1.trans (ht endp)
    have eq : i = stop := le.eq_or_lt.resolve_right fun lt => by
      have hv := x.step (List.getElem?_eq_getElem (lt_of_lt_of_le lt hl.1))
      simp [Valid,pc] at hv
    subst i
    exact ⟨[],.nil _,List.nil_prefix,fun _ => rfl⟩
  | cons r cs ih =>
    intro q h i xs mem le seg hb _ path endp dirs
    obtain ⟨edge,rest⟩ := List.isChain_cons_cons.mp path
    obtain ⟨⟨route,hr,guide⟩,future⟩ := dirs
    obtain ⟨v,hv,step⟩ := (mirror _ _ mem _ _ (g.chosen edge)).2 _ hr
    have hh : Guides x l.inp p route (l.last r)
        (project (g.between q r) l.role l.seats).length i stop := by
      intro j pulses ht hj test guard ins z hit site active
      refine ⟨fun _ _ seen => guide (seg.append ht) hj ?_ ?_ hit seen, ans hj hit site active⟩
      · simp only [signals,List.filter_append,List.length_append,Nat.le_add_right]
      rcases test with last | more
      · exact .inl last
      right
      rw [signals,List.filter_append,List.length_append]
      exact Nat.add_lt_add_left more _
    obtain ⟨track,eq⟩ := run_tracks hc hp hw hl le hb hh step
    rcases track with ⟨j,hj,part,next,atEnd⟩ | ⟨openAt,ys,part,tail,he⟩
    · have nextEnd : l.last (cs.getLastD r) := by
        cases cs <;> simpa [List.getLastD] using endp
      obtain ⟨ys,suffix,⟨v,hraw⟩,done⟩ := ih r v j _ hv hj (seg.append part) next atEnd rest nextEnd
        (by simp only [signals,List.filter_append,List.length_append]; rw [← eq] at future; exact future)
      refine ⟨_,part.append suffix,⟨v,by rw [operands,List.append_assoc,hraw]⟩,?_⟩
      intro exit
      rw [operands,done exit]
    exact ⟨ys,part,⟨tail ++ l.operands g r cs,by rw [operands,← List.append_assoc,he]⟩,
      fun exit => (openAt exit).elim⟩

end Lane
end Flow.Barriers

end Lachesis
