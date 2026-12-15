import Proofs.FA4Clc.Steer.Proposals
import Proofs.Kit.Barriers.Visits.Stream

/-! # Warp alignment at the response loads -/

namespace Lachesis.FA4Clc.Proof
open Front Flow.Barriers Mailbox

theorem checkedMasks :
    (decodeKernelText text).toOption.map (fun d => maskCheck d (masks d)) = some true := by
  native_decide

end Lachesis.FA4Clc.Proof
