import Proofs.Kit.Barriers.Continue.Grants
import Proofs.FA4Clc.Steer.Mailbox

/-! # Handle lifetime and storage -/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers Front

def storage (d : KDecoded) :=
  (GrantSlot.find d.body 12 (1024+280) 512).any fun a =>
    ((Footprints.array d 232448).any fun x => Footprints.fits x a.address 4) &&
    laterBarrier d.body a.barrier a.grant && a.check description d.body 200000 budget.liveness

theorem checkedSlot :
    (decodeKernelText text).toOption.map (fun d => storage d && mailbox d) = some true := by native_decide

#print axioms checkedSlot

end Lachesis.FA4Clc.Proof
