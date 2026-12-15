import Proofs.FA4.Matrix.Cases
import Proofs.FA4.Matrix.Other
import Proofs.FA4.Staging.Protocol

/-! # The protocol view of all matrix and staging instructions -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front Lachesis.Flow
open Cut (Slice)

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s : Slice} {pc base : Nat} {w : Bool}
  {v v' : State} {l : Log} {c : Call} {r : StepOut Loc}

theorem protocol (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hi : inspect (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) l)
    (hm : (pc,some c) ∈ l) (hp : v.pc = pc) (hf : v.fault = false)
    (he : Seen ((ℓ.prog d).env t) v (some (c.eval (s.word ℓ base t.1))))
    (ht : handles c.tag) (hv : Valid ((ℓ.prog d).env t) v r v') (hf' : v'.fault = false) :
    FA4.Records t.1 (signal (c.eval (s.word ℓ base t.1))) r := by
  have h := observed hi hm
  rcases (cases hd hc hs hi hm hp hf he ht).2 r v' hv hf' with hrec | ⟨op,ho,hr⟩
  · have heq : signal (c.eval (s.word ℓ base t.1)) = none := by
      rcases hrec with ⟨hm',_⟩ | ⟨hl,_⟩
      · obtain rfl := Option.some.inj (h.prod ((multiply_iff hs).mpr hm'))
        unfold productCall
        dsimp only
        split <;> rfl
      · obtain rfl := Option.some.inj (h.lane ((transfer_iff hs).mpr hl)).1
        unfold laneCall
        split <;> rfl
    rw [heq]
    exact hrec.other
  · obtain ⟨y,hy,hx⟩ := h.staging ((stageOp_iff hs).mpr ho)
    obtain rfl := Option.some.inj hy
    exact Staging.Op.protocol ho hx hr

end Lachesis.FA4.Matrix
