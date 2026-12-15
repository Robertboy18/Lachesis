import Proofs.FA4.Output.Soft.Peak

/-!
# The arithmetic dependencies checked on the two decoded shapes

Use a pair's rank among FMA and conversion instructions, and the rank of its
`add.rm` on the polynomial path. Snapshot shared intermediate words before
following either use. The decoder determines the physical registers holding
each P column and temporary result.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Flow.Origin (computes result occurrences)
open Lachesis.Front (KDecoded decodeKernelText)

def packed (o : Float.Arith) (m : Float.Mode := .rn) : AluOp := .flt o Float.f32 2 m false false

def convert : AluOp := .fcvt (.flt Float.f32) Float.f16 2 1 .rn false false false

def nonempty : AluOp := .fsetp ⟨true,false,true,true⟩ Float.f32 false 1
def threshold : AluOp := .fsetp ⟨false,true,true,false⟩ Float.f32 false 1

def sanitize {α : Type} (op : AluOp → List α → α) (lit : Nat → α) (peak : α) : α :=
  op .selp [peak,lit 0,op nonempty [peak,lit 0xff800000]]

def chooseArgs {α : Type} (op : AluOp → List α → α) (lit : Nat → α)
    (delta keep replace : α) : List α :=
  [keep,replace,op threshold [delta,lit 0xc1000000]]

def emulated (k : Nat) : Bool := 16 ≤ k && k < 48 && 6 ≤ k%8

namespace Graph

/-- The ends of the two max trees, K:fa4-1cta:2158 and :3247. -/
def peak (p : Bool) := (if p then 1761 else 2731) - first p
def current (p : Bool) := peak p + (if p then 0 else 7)
def offset (p : Bool) := peak p + (if p then 6 else 14)
def delta := peak false + 4
def factor := peak false + 9

def fma (cs : List Line) (k : Nat) : Nat := (occurrences cs (packed .fma))[k]?.getD cs.length

def cvt (cs : List Line) (k : Nat) : Nat := (occurrences cs convert)[k]?.getD cs.length

def rank (k : Nat) : Nat := 2*((k-16)/8) + k%2

def rounding (cs : List Line) (k : Nat) : Nat := (occurrences cs (packed .add .rm))[rank k]?.getD cs.length

/-- The first polynomial pair also prepares the common additive constant. -/
def clip (cs : List Line) (k : Nat) := rounding cs k - (if rank k = 0 then 3 else 1)
def fraction (cs : List Line) (k : Nat) := rounding cs k + 3
def poly (cs : List Line) (k : Nat) := fma cs (64 + 3*rank k + 2)

/-- Compute once per shape. All later origin lookups share these split points. -/
def cuts (cs : List Line) (p : Bool) : Std.HashSet Nat :=
  let common := [peak p, current p, offset p] ++ (if p then [] else [delta,factor])
  let extra := ((List.range 64).filter emulated).flatMap fun k =>
    [clip cs k,rounding cs k,fraction cs k,poly cs k]
  let pinned := common ++ (occurrences cs (packed .fma)).take 64 ++ extra
  Std.HashSet.ofList pinned

def normalized (cs : List Line) (p : Bool) : Origin :=
  sanitize Origin.alu imm (result cs (peak p))

def select (cs : List Line) : Origin → Origin → List Origin :=
  chooseArgs Origin.alu imm (result cs delta)

def pivot (cs : List Line) (p : Bool) : Origin :=
  if p then normalized cs p else .alu .selp (select cs (reg 2458) (normalized cs p))

def repeated (cs : List Line) (t : Array Origin.Table) : Bool :=
  computes cs t delta (single .mul)
    [reg 12,.alu (single .sub) [reg 2458,normalized cs false]] &&
  computes cs t (current false) .selp (select cs (reg 2458) (result cs (peak false))) &&
  result cs factor == .source (factor+1) (.reg 2853) &&
  computes cs t factor .selp (select cs (imm 0x3f800000) (.approx .ex2 true [result cs delta]))

def center (cs : List Line) (p : Bool) (t : Array Origin.Table) : Bool :=
  computes cs t (peak p) (pick 3) (inputs p) &&
  (if p then true else repeated cs t) &&
  result cs (current p) == .source (current p + 1) (.reg 1588) &&
  computes cs t (offset p) (single .sub)
    [.alu .mov [imm 0],.alu (single .mul) [reg 12,pivot cs p]]

def scores (p : Bool) (k : Nat) : Origin :=
  if p then pair (operand p (2*k)) (operand p (2*k+1)) else scorePair k

def argument (cs : List Line) (p : Bool) (k : Nat) : List Origin :=
  let c := result cs (offset p)
  [scores p k,reg 787,pair c c]

def coeff (n : Nat) : Origin :=
  let c := Origin.alu .mov [imm n]
  pair c c

def half (cs : List Line) (k l : Nat) : Origin := .part (result cs (fma cs k)) (32*l) 32

def clipped (cs : List Line) (k : Nat) : List Origin :=
  let low := fun l => Origin.alu (pick 2) [half cs k l, imm 0xc2fe0000]
  [low 0,low 1]

def residual (cs : List Line) (k : Nat) : List Origin :=
  [result cs (clip cs k),.alu (packed .sub) [result cs (rounding cs k),coeff 0x4b400000]]

/-- The three packed FMA stages of K:fa4-1cta:2437–2447. -/
def horner {α : Type} (op : AluOp → List α → α) (c : Nat → α) (x : α) : List α :=
  let a := op (packed .fma) [c 0x3d9df09d,x,c 0x3e6906a4]
  let b := op (packed .fma) [a,x,c 0x3f31f519]
  [b,x,c 0x3f800000]

/-- K:fa4-1cta:2452–2456 inserts the exponent by a wrapping integer addition. -/
def shifted {α : Type} (op : AluOp → List α → α) (mov : α → α) (lit : Nat → α)
    (integral mantissa : α) : α :=
  mov (op (.add 32) [op (.shl 32) [mov integral,lit 23],mov mantissa])

def expand (cs : List Line) (k l : Nat) : Origin :=
  shifted Origin.alu (fun t => .alu .mov [t]) imm
    (.part (result cs (rounding cs k)) (32*l) 32) (.part (result cs (poly cs k)) (32*l) 32)

def probability (cs : List Line) (k l : Nat) : Origin :=
  if emulated k then expand cs k l else .approx .ex2 true [half cs k l]

def polynomial (cs : List Line) (k : Nat) (t : Array Origin.Table) : Bool :=
  computes cs t (clip cs k) (.pack 32) (clipped cs k) &&
  computes cs t (rounding cs k) (packed .add .rm) [result cs (clip cs k),coeff 0x4b400000] &&
  computes cs t (fraction cs k) (packed .sub) (residual cs k) &&
  computes cs t (poly cs k) (packed .fma) (horner Origin.alu coeff (result cs (fraction cs k)))

def column (cs : List Line) (p : Bool) (k : Nat) (t : Array Origin.Table) : Bool :=
  computes cs t (fma cs k) (packed .fma) (argument cs p k) &&
  (if emulated k then polynomial cs k t else true) &&
  computes cs t (cvt cs k) convert [probability cs k 1,probability cs k 0]

def valid (d : KDecoded) (p : Bool) : Bool :=
  let cs := code d p
  let keep := cuts cs p
  let t := Origin.tables keep.contains cs
  center cs p t && (List.range 64).all (fun k => column cs p k t)

theorem checked {d : KDecoded} (h : decodeKernelText text = .ok d) (p : Bool) : valid d p := by
  have hv : (decodeKernelText text).toOption.map (fun d => [false,true].all (valid d)) =
      some true := by native_decide
  rw [h] at hv
  exact List.all_eq_true.mp (Option.some.inj hv) p (by cases p <;> simp)

end Graph

end Lachesis.FA4.Out.Softmax
