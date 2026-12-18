import Proofs.Kit.Barriers.Dispatch.Monitor
import Proofs.FA4Clc.Write.Formula
import Proofs.FA4Clc.Cues

/-!
# The issued cancellation protocol

K:fa4-clc-causal:69–75 broadcasts the shared base and the warp number
before the first branch. Warp 0 seeds both counters. Warp 14 requests
a cancellation and each thread acknowledges the response.
-/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers Front

def monitor (d : KDecoded) : Mailbox.Monitor :=
  let early := (d.body.takeWhile fun x => x.1.isNone).zipIdx.filter fun ((_,i),_) => i matches .shfl ..
  let base := (input false).base
  ⟨base+response.full,base+2344,base+response.offset,(input false).blockSize,14,0,
    fun i => (Out.sources i).isSome,(early.getLast?.map fun y => y.2+1).getD 0⟩

def mailbox (d : KDecoded) := (monitor d).audit description.crew 200000 description.control d budget.liveness

end Lachesis.FA4Clc.Proof
