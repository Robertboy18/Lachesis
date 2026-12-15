import Proofs.Kit.Barriers.Walk.Interpreter

/-!
# A finite control refinement

Supply substitutions from one cut to the next, and hints for presenting
the next live registers in its own variables. A proposed binding can
only survive when it actually equals the value after the checked steps.
The complete live frames at cuts are found during the check.
-/

namespace Lachesis.Flow.Barriers.Walk

open Exec.Protocol

section

structure Shift where
  inputs : InputsAt
  allow : Nat → Bool
  bind : Nat → Term
  suggest : Nat → Term → Term
  delta : Nat

def Shift.move (s : Shift) (h : Frame) : Frame :=
  let b := bank h.kept
  ⟨h.pc,h.kept.filterMap fun (d,x) => do
    let t ← x
    let v := s.suggest d t
    guard (v.supported s.allow && decide (b[d]? = some (some (v.bind s.bind))))
    return (d,some v)⟩

structure Refinement (Q K : Type) where
  word : LocalWord
  label : K → Q
  next : K → List K
  change : K → K → Shift

namespace Refinement

variable {Q K : Type} [DecidableEq Q] (r : Refinement Q K)
    (p : Program) (g : Schedule Q LocalWord Nat) (l : Lane Q)

def expected (a b : K) :=
  l.insertInits (r.label a) (project (g.between (r.label a) (r.label b)) l.role l.seats)

def go (a : K) (h : Frame) (b : K) : Except Failure Frame :=
  let s := r.change a b
  let ps := r.expected g l a b
  if count r.word ps = s.delta then
    (replay p s.inputs l.inp r.word (l.last (r.label b)) (p.code.size+1) h.pc (bank h.kept) 0 ps).map s.move
  else .error (.unmatched h.pc ps [])

/-- Close the live frames of a finite control. A transition can also check the data operands. -/
def edges (act : K → Frame → K → Except Failure Frame) (a : K) (h : Frame) : List K → Except (K × Failure) (List (K × Frame))
  | [] => .ok []
  | b :: bs =>
    match act a h b with
    | .error f => .error (b,f)
    | .ok v => (edges act a h bs).map ((b,v) :: ·)

inductive Issue (K : Type)
  | fuel (n : Nat)
  | step (a : K) (h : Frame) (b : K) (f : Failure)
  deriving Repr

variable [DecidableEq K]

variable (act : K → Frame → K → Except Failure Frame)

def loop : Nat → List (K × Frame) → List (K × Frame) → Except (Issue K) Nat
  | 0,seen,_ => .error (.fuel seen.length)
  | _+1,seen,[] => .ok seen.length
  | n+1,seen,(a,h)::todo =>
    if (a,h) ∈ seen then loop n seen todo else
    match edges act a h (r.next a) with
    | .error (b,f) => .error (.step a h b f)
    | .ok more => loop n ((a,h)::seen) (more ++ todo)

def check (fuel : Nat) (start : K) (h : Frame) :=
  (r.loop act fuel [] [(start,h)]).toOption.isSome

end Refinement

end

/-! ## A positive result supplies a successor for every edge of the refinement -/

section

theorem Shift.transfer {s : Shift} {ρ ρ' : Valuation} {h : Frame} {u : State}
    (e : ∀ i, s.allow i → (s.bind i).eval ρ = ρ' i) (hh : Holds ρ (bank h.kept) u) :
    Holds ρ' (bank (s.move h).kept) u := by
  apply hh.realizes e
  apply List.all_eq_true.mpr
  rintro x hx
  obtain ⟨⟨d,v⟩,_,ht⟩ := List.mem_filterMap.mp hx
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ht
  obtain ⟨t,_,_,ok,rfl⟩ := ht
  exact (Option.guard_eq_some' _).mp ok

namespace Refinement

variable {Q K : Type} {r : Refinement Q K}
    {act : K → Frame → K → Except Failure Frame} {a b : K} {h : Frame}
    {xs todo seen : List (K × Frame)} {n k : Nat}

private theorem contains {bs : List K} (ok : edges act a h bs = .ok xs)
    (inB : b ∈ bs) : ∃ v, (b,v) ∈ xs ∧ act a h b = .ok v := by
  induction bs generalizing xs with
  | nil => contradiction
  | cons c bs ih =>
    rw [edges] at ok
    cases eq : act a h c with
    | error => simp [eq] at ok
    | ok u =>
      rw [eq] at ok
      cases ht : edges act a h bs with
      | error => simp [ht,Except.map] at ok
      | ok rest =>
        rw [ht] at ok
        cases ok
        rcases List.mem_cons.mp inB with rfl|mem
        · exact ⟨_,List.mem_cons_self,eq⟩
        obtain ⟨v,hv,step⟩ := ih ht mem
        exact ⟨_,List.mem_cons_of_mem _ hv,step⟩

variable [DecidableEq K]

private theorem closed (ok : r.loop act n seen todo = .ok k) :
    ∃ T : List (K × Frame), seen ⊆ T ∧ todo ⊆ T ∧ ∀ a h, (a,h) ∈ T → (a,h) ∉ seen →
      ∀ b ∈ r.next a, ∃ v, (b,v) ∈ T ∧ act a h b = .ok v := by
  induction n generalizing seen todo with
  | zero => contradiction
  | succ n ih =>
    cases todo with
    | nil => exact ⟨seen,List.Subset.refl _,List.nil_subset _,fun _ _ h no => (no h).elim⟩
    | cons t todo =>
      obtain ⟨c,u⟩ := t
      rw [loop] at ok
      split at ok
      · rename_i mem
        obtain ⟨T,sub,sub',step⟩ := ih ok
        exact ⟨T,sub,List.cons_subset.mpr ⟨sub mem,sub'⟩,step⟩
      cases hx : edges act c u (r.next c) with
      | error err => obtain ⟨_,_⟩ := err; simp [hx] at ok
      | ok more =>
        rw [hx] at ok
        obtain ⟨T,sub,sub',step⟩ := ih ok
        obtain ⟨mem,sub⟩ := List.cons_subset.mp sub
        have left : more ⊆ T := fun _ h => sub' (List.mem_append_left _ h)
        have right : todo ⊆ T := fun _ h => sub' (List.mem_append_right _ h)
        refine ⟨T,sub,List.cons_subset.mpr ⟨mem,right⟩,?_⟩
        intro a h inT fresh b inB
        by_cases eq : (a,h) = (c,u)
        · cases eq
          obtain ⟨v,hit,go⟩ := contains hx inB
          exact ⟨v,left hit,go⟩
        exact step a h inT (by simp [eq,fresh]) b inB

theorem certificate (ok : r.check act n a h) :
    ∃ T : List (K × Frame), (a,h) ∈ T ∧ ∀ a h, (a,h) ∈ T →
      ∀ b ∈ r.next a, ∃ v, (b,v) ∈ T ∧ act a h b = .ok v := by
  cases ht : r.loop act n [] [(a,h)] with
  | error => simp [check,ht,Except.toOption] at ok
  | ok =>
    obtain ⟨T,_,mem,step⟩ := closed ht
    exact ⟨_,mem List.mem_cons_self,fun a h hit => step a h hit (by simp)⟩

end Refinement

end

end Lachesis.Flow.Barriers.Walk
