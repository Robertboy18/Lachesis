import Proofs.FA4Clc.Output.Order
import Proofs.Kit.ByLocation

/-!
# Safety of the shared output staging area

A correction lane writes a vector or its zero fallback. A copied
byte must have a matching write, even when other bytes of the box
are clipped away.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {l : Loc}

theorem Context.protected (H : Context w f tape G) (coherent : ∀ e, ¬G.IsNc e)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → Touch w f G e) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  refine Exec.Protected.of_data H.run.admitted coherent classify ?_ Touch.data
    (Touch.origin H) Touch.num ?_ ?_
  · rintro a _ h hl ⟨loc,val,ev⟩ hit
    obtain ⟨_,_,_,rfl⟩ := h.local hl
    simp only [Exec.In,Exec.fp,ev,List.mem_singleton] at hit
    subst loc
    rw [Exec.wv,ev,H.run.events.initial_value ev]
    rfl
  · intro e x h h' hl hl' hw ne _
    cases h with
    | drain h => exact (h.read hw).elim
    | write h =>
      cases h' with
      | write h' => exact h.order H h' hl hl' ne
      | drain h' => exact h.order_drain H h' hl hl' ne
  intro e h hl read
  cases h with
  | write h => exact (h.access.2 read).elim
  | drain h => exact h.cover H hl

end Lachesis.FA4Clc.Proof.Output
