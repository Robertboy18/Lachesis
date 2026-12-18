import Proofs.Kit.Realizable.Units
import Proofs.Kit.Ordinary

/-!
# Facts for admitting a prefix

An admitted prefix of a defined program supplies a choice for each
live thread. The serial construction also needs the source of each
copy and the order of operand reads within an MMA issue.
-/

namespace Lachesis.Realizable

open Exec Lachesis.Real

section Step

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta]
  [DecidableEq Clu] [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R}

/-- At a whole, admitted prefix, absence of undefined behavior supplies a
choice. The returned values need not yet agree with the last writes. -/
theorem enabled (hu : ¬P.Undefined) {rs : Th → List (StepOut L)} (hr : P.Runs rs)
    {E : Type} {G : Exec (ids Th Cta Clu L) E} (hx : P.Executes rs G) (ha : G.Admitted)
    {t : Th} {s : TState R} (h : Run (P.env t) (P.env t).start (rs t) s)
    (live : ¬Exited (P.env t) s) : ∃ r s', Valid (P.env t) s r s' := by
  by_contra hn
  exact hu (Prog.OrdinaryFailure.undefined ⟨rs, hr, ⟨t, s, h, live, fun r s' hv => hn ⟨r,s',hv⟩⟩, E, G, hx, ha⟩)

end Step

/-- The two input obligations shared by full and restricted admission.
They concern values, so setting sc has no effect on them. -/
structure Answers {I : Ids} {E : Type} (G : Exec I E) : Prop where
  waits : G.WaitsSatisfied
  reads : ∀ r, G.Reads r → ¬G.IsInit r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)

/-- Instantiate the SC order allowed by Ranked. -/
def byRank {I : Ids} {E : Type} (G : Exec I E) (ρ : E → Nat) : Exec I E :=
  { G with sc := fun a b => G.ScFence a ∧ G.ScFence b ∧ ρ a < ρ b }

theorem run_valid {R L : Type} [DecidableEq R] {env : Env R L}
    {s t : TState R} {rs : List (StepOut L)} (h : Run env s rs t) {r} (hr : r ∈ rs) :
    ∃ x y, Valid env x r y := by
  induction rs generalizing s with
  | nil => cases hr
  | cons b bs ih =>
    obtain ⟨_,h,h'⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_,_,h⟩
    · exact ih h' hr

theorem closed {R L : Type} [DecidableEq R] {env : Env R L} :
    ∀ {s t : TState R} {rs}, Run env s rs t → ∀ r ∈ rs, r.Closed := by
  intro s t rs h r hr
  obtain ⟨_,_,hv⟩ := run_valid h hr
  exact ⟨hv.issueAlone,sourced hv⟩

/-! ## An MMA's unit does not signal

Only the MMA arm emits its issue. Its operands and any result precede
the tier reserved for signals, including when every row is masked. -/

section Mma

variable {R L : Type} [DecidableEq R] {env : Env R L}
  {d : Nat} {shape : Nat × Nat} {addr : List Nat}

theorem mma_tier {T : Type} {rs : T → List (StepOut L)} {s t : TState R}
    {x : T} {i u j : Nat} {a : Access L Nat .unit}
    (h : Run env s (rs x) t) (asyncOp : ownAt rs x i 0 u = some (.issue (.mma d shape addr)))
    (acc : unitAt rs x i u j = some a) : tier a ≤ 2 := by
  simp only [unitAt,Option.bind_eq_some_iff] at acc
  obtain ⟨r,hr,bs,hu,ha⟩ := acc
  simp only [ownAt,hr,Option.bind_some,Option.bind_eq_some_iff] at asyncOp
  obtain ⟨st,hst,hi⟩ := asyncOp
  obtain ⟨y,z,hv⟩ := run_valid h (List.mem_of_getElem? hr)
  exact (unit_facts hv (List.mem_of_getElem? hu)).2.1 d shape addr
    (by rw [hst]; exact List.mem_of_getElem? hi) a (List.mem_of_getElem? ha)

end Mma

end Lachesis.Realizable
