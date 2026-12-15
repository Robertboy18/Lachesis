import Proofs.FA4.Matrix.Inspect

/-! # The coordinates of a tensor load in a checked path

The safety check `Staging.Op.matches` does not constrain the row, head or batch of a read-only input. Check the terms in that same log. The only two row expressions for K and V reflect the peeled first load and the reverse-counting loop (K:327–328, 337, 526–527). The two Q halves use the same query block with offsets 0 and 128 (K:347, 439).
-/

namespace Lachesis.FA4.Out

open Lachesis.Flow
open Cut (Frame raw km1 rowBase)
open Staging (Source)

def rowTerm (peel : Bool) : Source → Term
  | .q g => if g = 0 then rowBase else .binary (.add 32) rowBase (.lit 128)
  | .kv _ =>
    let block := if peel then km1 else
      .binary (.sub 32) (.binary (.add 32) raw (.lit 4294967294)) (.var 4)
    .binary (.shl 32) block (.lit 7)

def loadCall (a : Frame) (s : Source) (u : Nat) : Call :=
  ⟨.loadBox, [.lit (1024+(s.base 1 0 a.u+16384*u)), .lit (Front.paramGeneric+(s.idx+1)*262144),
    .lit (1024+s.full 1 0 a.u), .lit (64*u), rowTerm (a.stage == .peel) s, .var 7, .var 8]⟩

def loadCheck : Cut.Check := fun a l =>
  if a.t / 32 = 14 then l.all fun z =>
    match Matrix.stageOp a z.1 with
    | some (.load s u) => z.2 == some (loadCall a s u)
    | _ => true
  else true

end Lachesis.FA4.Out
