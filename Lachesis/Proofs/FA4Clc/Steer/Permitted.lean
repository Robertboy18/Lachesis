import Proofs.FA4Clc.Steer.Proposals
import Proofs.Kit.Warp.Blocks

/-! # Verify the allocator and sparse post restrictions on the decoded body -/

namespace Lachesis.FA4Clc.Proof
open Front

def limited (d : KDecoded) :=
  (d.body.all fun z => Warp.objectWaits z.2) && permits d

theorem permitted :
    (decodeKernelText text).toOption.map limited = some true := by native_decide

end Lachesis.FA4Clc.Proof
