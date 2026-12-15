import Proofs.FA4.Staging.Issue
import Proofs.FA4.Matrix.Presence

/-! # The staging trace of a checked profile -/

namespace Lachesis.FA4.Staging

open Lachesis.Front Lachesis.Flow
open Lachesis.FA4.Matrix (inspect observed stageOp_iff prior_staging)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}

theorem trace (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (H : Cut.View inspect d f) : Trace d f := by
  refine ⟨prior_staging H,?_⟩
  rintro t i r hr ⟨op,ho⟩
  obtain ⟨s,l,pc,c,base,v,v',hs,hi,_,hm,hp,_,hf,he,hv,hf'⟩ := H.step hr
  rw [hp] at ho ⊢
  obtain ⟨y,rfl,hy⟩ := (observed hi hm).staging ((stageOp_iff hs).mpr ho)
  obtain ⟨hx,hz⟩ := Op.ordinary hy
  exact ⟨op,ho,(Op.record_step hd hc hf he ho hy).2 _ _ hv
    (hf' (by simpa using hx) (by simpa using hz))⟩

end Lachesis.FA4.Staging
