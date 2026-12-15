import Proofs.FA4Clc.Routing.Frames
import Proofs.FA4Clc.Routing.Inspect

/-! # The lane directions, sites and phase counts on every edge of the generated graph -/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Front

private theorem inspected :
    (decodeKernelText text).toOption.map
      (fun d => Proof.inspect d fun g => balanced g && calibrated d g) = some true := by
  native_decide

theorem verified {d : KDecoded} {g : Schedule Cut LocalWord Nat}
    (hd : decodeKernelText text = .ok d) (checked : Checked d g) :
    balanced g ∧ calibrated d g := by
  have ok : Proof.inspect d (fun g => balanced g && calibrated d g) := FA4.of_decode inspected hd
  exact Bool.and_eq_true_iff.mp (checked.inspect ok)

#print axioms verified

end Lachesis.FA4Clc.Proof.Routing
