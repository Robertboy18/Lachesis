import Proofs.FA4.Warp.Facts
import Proofs.Kit.Warp.Election

/-! Each FA4 warp uses the same successful election result over all its tiles. -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp

theorem warp_elect {d : KDecoded} {ℓ : KLaunch}
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs) :
    ∃ wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool,
      (∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃! u : Fin ℓ.nctas × Fin ℓ.nthreads,
        u.1 = t.1 ∧ u.2.val / 32 = t.2.val / 32 ∧ wins u) ∧ Elections ℓ d runs wins := by
  obtain ⟨_, _, _, _, C, hw⟩ := warp_facts hd
  exact winners hw (warp_block hd hc) (full_warps hd hc) hr hP

end Lachesis.FA4
