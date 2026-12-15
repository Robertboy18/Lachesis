import Proofs.FA4.Matrix.FromView
import Proofs.FA4.Staging.FromView

/-! # Existence and inversion at every handled tag, including the first unexecuted step -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front Lachesis.Flow
open Cut (Slice)

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {s : Slice} {pc base : Nat} {w : Bool}
  {v : State} {l : Log} {c : Call}

theorem cases (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hi : inspect (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) l)
    (hm : (pc,some c) ∈ l) (_hp : v.pc = pc) (hf : v.fault = false)
    (he : Seen ((ℓ.prog d).env t) v (some (c.eval (s.word ℓ base t.1))))
    (ht : handles c.tag) :
    (∃ r v', Valid ((ℓ.prog d).env t) v r v') ∧
      ∀ r v', Valid ((ℓ.prog d).env t) v r v' → v'.fault = false →
        Records ℓ t w (s.pos pc) r ∨ Staging.Records ℓ d t w (s.pos pc) r := by
  have h := observed hi hm
  rcases h.classified rfl ht with hm' | hl | hx
  · obtain rfl := Option.some.inj (h.prod hm')
    have hstep := product_step hd hc ((multiply_iff hs).mp hm') hf he
    exact ⟨hstep.1,fun r v' hv hf' => .inl (hstep.2 r v' hv hf')⟩
  · obtain rfl := Option.some.inj (h.lane hl).1
    have hstep := lane_step (w := w) ((transfer_iff hs).mp hl) hf he
    exact ⟨hstep.1,fun r v' hv hf' => .inl (hstep.2 r v' hv hf')⟩
  · obtain ⟨op,ho⟩ := Option.isSome_iff_exists.mp hx
    obtain ⟨y,hy,hx⟩ := h.staging ho
    obtain rfl := Option.some.inj hy
    have hocc := (stageOp_iff hs).mp ho
    have hstep := Staging.Op.record_step hd hc hf he hocc hx
    exact ⟨hstep.1,fun r v' hv hf' => .inr ⟨op,hocc,hstep.2 r v' hv hf'⟩⟩

end Lachesis.FA4.Matrix
