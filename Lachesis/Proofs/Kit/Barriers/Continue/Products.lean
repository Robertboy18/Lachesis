import Proofs.Kit.Barriers.Continue.Range
import Proofs.Kit.Matrix.Operands
import Proofs.Kit.Matrix.Multiply

/-!
# Single-CTA products from their observed operands

Look at the registers needed for the shape, leaving the accumulation
bit to the ordinary availability test. Construct the operation with
the model on literals. Use exactly its descriptor offsets, rows,
output lanes, legality and architecture. Require a nonempty output
for the common theorem about issue records.
-/

namespace Lachesis.Flow.Barriers.Products
open Front Exec.Protocol

/-- An environment for instructions on literals. It cannot resolve
addresses or supply values for any missing registers. -/
private def literals : Env Nat Unit where
  code := []
  tid := 0
  locate := fun _ _ _ => none
  ctaSize := 1
  cluSize := 1
  bar := fun _ => ()
  round := fun _ => ()
  meet := fun _ => ()

def build (k : MmaKind) (o : Nat) (atmem : Option Nat) (dst a b i : Nat) (acc : Bool) :=
  literals.mmaOf {} k (.imm dst) o (.imm a) atmem (.imm b) (.imm i) [] none (.imm acc.toNat)

def inBounds (x : Var) (kind : MmaKind) (a : Nat) (tr : Bool) (size : Nat) : Bool :=
  (Desc.of a).any fun dc => (dc.offsets kind tr size).all fun j => Footprints.fits x j 1

def check (x : Var) (arch : Nat) (u : Mma) :=
  u.ok && (u.arith arch).isSome && !u.cells.isEmpty &&
    (u.aTmem || inBounds x u.kind u.a u.transA u.m) && inBounds x u.kind u.b u.transB u.n

def sources : Instr Nat → Option (List (Src Nat))
  | .mma _ d _ a _ b i [] none _ => some [d,a,b,i]
  | _ => none

def allow (x : Var) (arch : Nat) : Instr Nat → List Nat → Bool
  | .mma k _ o _ atmem _ _ [] none _,[dst,a,b,i] =>
    [false,true].all fun acc => (build k o atmem dst a b i acc).any (check x arch)
  | .shfl ..,_ | _,[] => true
  | _,_ => false

def watch (x : Var) (arch : Nat) : Watch := ⟨sources,fun _ _ p => allow x arch p.2⟩

def audit {Q : Type} (s : Description Q) (fuel n capacity arch : Nat) (d : KDecoded) :=
  (Footprints.array d capacity).any fun x =>
    (watch x arch).sweep s.crew d.body fuel s.control n

end Lachesis.Flow.Barriers.Products
