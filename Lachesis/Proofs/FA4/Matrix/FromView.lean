import Proofs.FA4.Matrix.Issue
import Proofs.FA4.Matrix.Transfer
import Proofs.FA4.Matrix.Presence

/-! # The Tensor Memory trace of a checked profile -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front Lachesis.Flow

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}

theorem trace (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (H : Cut.View inspect d f) : Trace d f := by
  refine ⟨prior_required H,?_,prior_mark H,?_,?_,?_⟩
  · intro t i r hr ht
    obtain ⟨s,l,pc,c,base,v,v',hs,hi,_,hm,hp,_,hf,he,hv,hf'⟩ := H.step hr
    rw [hp] at ht ⊢
    have h := observed hi hm
    rcases ht with ht | ht
    · obtain rfl := h.prod ((multiply_iff hs).mpr ht)
      have hv' : v'.fault = false := by
        apply hf' <;> simp only [Option.map_some,productCall] <;> split <;> simp
      exact (product_step hd hc ht hf he).2 _ _ hv hv'
    · obtain rfl := (h.lane ((transfer_iff hs).mpr ht)).1
      have hv' : v'.fault = false := by
        apply hf' <;> simp only [Option.map_some,laneCall] <;> split <;> simp
      exact (lane_step (w := f.wins t) ht hf he).2 _ _ hv hv'
  · rintro t p u ⟨i,hr,rfl⟩ ht hu
    obtain ⟨s,l,pc,c,base,v,v',hs,hi,hl,hm,hp,_⟩ := H.step (List.getElem?_eq_getElem hr)
    rw [hp] at ht hu ⊢
    have h := (observed hi hm).lane ((transfer_iff hs).mpr ht)
    exact prior hl (h.2 u (endpoints_mem hu))
  · rintro t p ⟨i,hr,rfl⟩ hw
    obtain ⟨s,l,pc,c,base,v,v',hs,hi,_,hm,hp,_⟩ := H.step (List.getElem?_eq_getElem hr)
    rw [hp] at hw ⊢
    exact (mustMark_iff hs).mp ((observed hi hm).sync hw)
  · intro t i r m hr hmark
    obtain ⟨s,l,pc,c,base,v,v',_,hi,_,hm,hp,hpc,hf,he,hv,hf'⟩ := H.step hr
    rw [hp] at hmark ⊢
    obtain rfl := (observed hi hm).mark hmark
    exact m.record_step hpc hf he hv (hf' (by cases m <;> simp [Marker.call]) (by cases m <;> simp [Marker.call]))

end Lachesis.FA4.Matrix
