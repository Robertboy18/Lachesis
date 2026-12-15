import Proofs.FA4.Flow.Allocation
import Proofs.FA4.Flow.Census
import Proofs.FA4.Warp.Register
import Proofs.FA4.Matrix.Inspect
import Proofs.FA4.Protocol.Inspect
import Proofs.FA4.Stats.Inspect

/-!
# A single check over all paths

The instruction checks run on the log of the same path as the control and register check. Every effect must have a handler. The LSE guard, unlike the other checks, also depends on which of the two branches for the last rows were taken.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded paramGeneric)

def simple (c : Call) : Bool :=
  match c.tag with
  | .load (.sp .param) .. | .exit => true
  | .prefetchMap => [5,6,7,8].any fun i => c.args == [.lit (paramGeneric + (i+1)*262144)]
  | _ => false

def dispatch (pc : Nat) (c : Call) : Bool :=
  Protocol.handles c.tag || Matrix.handles c.tag || Meetings.handles c.tag ||
  Stats.handles pc c.tag || resource pc || simple c || c.tag == .store .global 4 1

def inspect : Check := fun a l =>
  allocCheck a l && Meetings.inspect a l && Protocol.inspect a l &&
  Matrix.inspect a l && Stats.inspect a l &&
  l.all fun z => z.2.all (dispatch z.1)

def lse (a : Frame) (x y : Bool) (pc : Nat) (c : Call) : Bool :=
  if c.tag = .store .global 4 1 then
    a.stage == .tail && 256 ≤ a.t && a.t < 384 &&
    [0,1].any fun k =>
      pc == 4772 + 8*k && !(if k = 0 then x else y) && c.args == [lseTerm k (a.t%128)]
  else true

def inspectAll (table : Census) : Inspection := fun code a _ x y l =>
  inspect a l && meetCheck code table a l && l.all (fun z => z.2.all (lse a x y z.1))

/-- Build the representative meeting lists once per program. -/
def accepts (d : KDecoded) : Bool :=
  Checked (inspectAll (census d.body.toArray)) d

end Lachesis.FA4.Cut
