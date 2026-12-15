import Proofs.FA4Clc.Steer.Control
import Proofs.FA4Clc.Launch

/-! # The static check and all control cases for every launch lane -/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Flow Flow.Barriers Flow.Barriers.Walk Front

def unguarded : Flow.Line → Bool
  | (g,.ld .weak (.sp .shared) 8 [_,_] _) => g.isNone
  | _ => true

def arguments (d : KDecoded) :=
  d.sregs == [.tid .x,.ctaid .x,.ctaid .y,.ctaid .z] && Warp.slots 262144 d &&
    decide (d.V.vars.map (·.name)).Nodup && d.body.all (fun gi => !Warp.writesParam gi.2) &&
    d.body.all unguarded

def steering (d : KDecoded) (g : Schedule Cut LocalWord Nat) : Bool :=
  arguments d && (prepare d.body 32).any fun p =>
    broadcasts d p && description.crew.lanes.all fun l =>
      refinement.check (refinement.go p g l) 1024 root (entry ((l.start.constants.lookup 0).getD 0))

end Lachesis.FA4Clc.Proof
