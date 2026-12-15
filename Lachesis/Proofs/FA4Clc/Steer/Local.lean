import Proofs.FA4Clc.Steer.Fields
import Proofs.Kit.Barriers.Continue.Queries
import Proofs.FA4Clc.Plan

/-! # The same continuation check with the liveness budget of the phase audit -/

namespace Lachesis.FA4Clc.Proof
open Front Flow.Barriers

theorem defined : (decodeKernelText text).toOption.map
    (fun d => Operands.allowed d budget.liveness) = some true := by native_decide

theorem locations : (decodeKernelText text).toOption.map fields = some true := by native_decide

theorem queries : (decodeKernelText text).toOption.map
    (Queries.test budget.liveness budget.liveness) = some true := by native_decide

end Lachesis.FA4Clc.Proof
