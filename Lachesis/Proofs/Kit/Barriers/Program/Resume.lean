import Proofs.Kit.Barriers.Program.Generate
import Proofs.Kit.Barriers.Continue.Queries

/-! # Register transfer without replies from other lanes -/

namespace Lachesis.Flow.Barriers

/-- A projected election or shuffle result requires a meeting. A rank-zero
map can supply a value only when its address is inside the CTA's window. -/
def resumeBank (inp : Inputs) (b : Bank) (pc : Nat) (i : Instr Nat) : Bank :=
  let drop := match i with
    | .elect .. | .shfl .. => true
    | .mapa _ a (.imm 0) => !((constant inp b a).any fun n => decide (n < PTX.ctaSharedWindow))
    | _ => false
  if drop then Queries.forget b i else revise inp b pc i

end Lachesis.Flow.Barriers
