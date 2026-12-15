import Proofs.Kit.Barriers.Continue.Multiply
import Proofs.FA4Clc.Plan

/-! # Ask for shape operands at each single-CTA product -/

namespace Lachesis.FA4Clc.Proof
open Front Flow.Barriers

def products := Products.audit description 200000 budget.liveness 232448 Env.b300

theorem productsReady : (decodeKernelText text).toOption.map
    products = some true := by native_decide

end Lachesis.FA4Clc.Proof
