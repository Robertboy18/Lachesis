import Proofs.Kit.Barriers.Access.Offsets
import Proofs.Kit.Barriers.Program.WatchProof
import Proofs.FA4Clc.Plan

/-! # Shared words and replies reserved without learning the work -/

namespace Lachesis.FA4Clc.Proof

open Flow.Barriers Front

def reservations : List Band :=
  [⟨1024,1264,.counter⟩,⟨3360,3376,.counter⟩,⟨3376,3392,.response⟩]

def checkReservations (d : KDecoded) :=
  let s := description
  (Band.audit reservations).sweep s.crew d.body 50000 s.control budget.liveness

end Lachesis.FA4Clc.Proof
