import Proofs.FA4.Staging.Input
import Proofs.FA4.Staging.Output

/-! # Shared staging: all conflicting accesses and all data reads -/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {e x : E} {l : Loc} {c g : Nat} {b : Batch ℓ}

private theorem apart {c' : Nat} (hi : InRange G e c b.base 32768)
    (ho : InRange G x c' (oBase g) 32768) (hg : g < 2) (hl : G.In e l) (hl' : G.In x l) : False := by
  obtain ⟨-,n,hlo,-,-,hhi⟩ := hi.meet ho hl hl'
  have := b.bounds
  unfold oBase at hhi
  omega

variable (H : Execution d f G) (T : Trace d f)
include H T

theorem Touch.order (hx : Touch d f G e) (hy : Touch d f G x)
    (hl : G.In e l) (hl' : G.In x l) (hwr : G.Writes e) (hne : e ≠ x) (hd : ¬G.SameUnit e x) :
    G.Cause e x ∨ G.Cause x e := by
  cases hx with
  | fill h =>
    cases hy with
    | fill h' => exact h.order H T h' hl hl' hne hd
    | consume h' => exact h.order_mma H T h' hl hl' hne
    | write h' => exact (apart h.range h'.range h'.half hl hl').elim
    | drain h' => exact (apart h.range h'.inside h'.half hl hl').elim
  | write h =>
    cases hy with
    | fill h' => exact (apart h'.range h.range h.half hl' hl).elim
    | consume h' => exact (apart h'.inside h.range h.half hl' hl).elim
    | write h' => exact h.order H T h' hl hl' hne
    | drain h' => exact h.order_drain H T h' hl hl' hne
  | consume h => exact (h.read hwr).elim
  | drain h => exact (h.read hwr).elim

theorem Touch.cover (h : Touch d f G e) (hl : G.In e l) (hr : G.Reads e) :
    ∃ x, Touch d f G x ∧ G.Writes x ∧ G.In x l ∧ x ≠ e ∧ G.Cause x e := by
  cases h with
  | fill h => exact (h.no_read hr).elim
  | consume h => exact h.cover H T hl
  | write h => exact (h.access.2 hr).elim
  | drain h => exact h.cover H T hl

end Lachesis.FA4.Staging
