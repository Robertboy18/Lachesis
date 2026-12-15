import Proofs.FA4.Matrix.Trace
import Proofs.FA4.Staging.Inspect

/-!
# Checking matrix instructions in a cut

Site selection only distinguishes the first, interior and last intervals.
Use inner indices 0, 1 and 2 respectively in the site predicates. The
instruction operands still use the frame's slot residue and first-PV bit.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Flow
open Cut (Frame)

instance (k : Nat) (p : Point) : Decidable (ProductSite k p) := by
  unfold ProductSite; dsimp only; infer_instance

instance (k t z : Nat) (a : Lane) : Decidable (a.valid k t z) := by
  rcases a with ⟨_|_|_|_|_,_,_⟩ <;> unfold Lane.valid <;> dsimp only <;> infer_instance

instance (k t : Nat) (p : Point) : Decidable (LaneSite k t p) := by
  unfold LaneSite; dsimp only; infer_instance

def tile (a : Frame) : Bool := a.stage != .entry && a.stage != .drain
def index (a : Frame) : Nat :=
  if a.stage = .peel then 0 else if a.stage = .loop then 1 else 2

def multiply (a : Frame) (pc : Nat) : Bool :=
  tile a && a.win && a.t/32 == 12 && decide (ProductSite 2 ⟨1,index a,pc⟩)

def transfer (a : Frame) (pc : Nat) : Bool :=
  tile a && decide (LaneSite 2 a.t ⟨1,index a,pc⟩)

def stageOp (a : Frame) (pc : Nat) := Staging.site a (tile a) (index a) pc

def mustMark (a : Frame) (pc : Nat) : Bool :=
  tile a && (marker pc).isSome &&
    (if pc < 1177 then decide (a.t/32 = 12 ∧ Site.stage 2 (index a) pc 753 989)
     else if pc < 3571 then decide (a.t < 256 ∧ Site.stage 2 (index a) pc 2531 3449)
     else decide (4041 ≤ pc ∧ a.t/128 = 2 ∧ index a = 2))

def handles : Tag → Bool
  | .tcLd _ | .tcSt _ | .mma .. | .loadBox | .storeBox | .store .shared 4 4 => true
  | _ => false

def signal : Effect → Option Act
  | ⟨.loadBox,_::_::mb::_⟩ => some (.load (mb-1024))
  | _ => none

def productCall (a : Frame) (pc : Nat) : Call :=
  let b := Part.ofPC pc
  if b.isPV then
    let x := pv b.half ((2*a.u+5)%3) b.j (!a.first || b.j != 0)
    ⟨.mma 0 (some (8*b.j)),
      [.lit x.d,.lit (64+128*b.half),.lit x.b,.lit 136380432,.lit x.accumulate.toNat]⟩
  else
    let x := qk b.half (2*a.u%3) b.j (b.j != 0)
    ⟨.mma 0 none,[.lit x.d,.lit x.a,.lit x.b,.lit 136314896,.lit x.accumulate.toNat]⟩

def laneCall (t pc : Nat) : Call :=
  ⟨if laneStore pc then .tcSt (laneN pc) else .tcLd (laneN pc),[.lit (laneAddr t pc)]⟩

def Marker.call : Marker → Call
  | .before => ⟨.fence .tcBefore,[]⟩
  | .after => ⟨.fence .tcAfter,[]⟩
  | .wait b => ⟨.tcWait b,[]⟩
  | .sync => ⟨.barWarp,[]⟩

def endpoints (pc : Nat) : List Nat :=
  if 3572 ≤ pc ∧ pc ≤ 3780 then [3571,3781,3782,3783]
  else if 3801 ≤ pc ∧ pc ≤ 4009 then [3800,4010,4011,4012]
  else []

def present (l : Log) (pc : Nat) : Bool := l.any fun z => z.1 == pc

def accepts (a : Frame) (l : Log) (pc : Nat) (c : Option Call) : Bool :=
  let m := multiply a pc
  let u := transfer a pc
  let st := stageOp a pc
  (!m || c == some (productCall a pc)) &&
  (!u || c == some (laneCall a.t pc) && (endpoints pc).all (present l)) &&
  (st.all fun x => c.any fun z => x.matches a z) &&
  ((marker pc).all fun x => c == some x.call) &&
  (!decide (marker pc = some .sync) || mustMark a pc) &&
  (!(c.any fun z => handles z.tag) || m || u || st.isSome)

/-- Prune the closed set of PCs once, independently of the inspected frame. -/
def candidates : List Nat :=
  (List.range 4803).filter fun pc =>
    (marker pc).isSome ||
    ((Part.ofPC pc).j < 8 && ((Part.ofPC pc).code true == pc || (Part.ofPC pc).code false == pc)) ||
    ((Lane.ofPC 0 pc).j < 8 && ((Lane.ofPC 0 pc).pc 0 == pc || (Lane.ofPC 0 pc).pc 1 == pc)) ||
    (Staging.Op.ofPC pc).any (fun op => op.pc 0 == pc || op.pc 1 == pc)

def needed (a : Frame) (pc : Nat) : Bool :=
  multiply a pc || transfer a pc && (pc < 3572 || 4042 ≤ pc) ||
  mustMark a pc || (stageOp a pc).isSome

def inspect : Cut.Check := fun a l =>
  (l.all fun z => accepts a l z.1 z.2) &&
  (candidates.all fun pc => !needed a pc || present l pc)

end Lachesis.FA4.Matrix
