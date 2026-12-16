import Proofs.FA4.Output.Soft.Peak

/-!
# Arithmetic dependencies in a softmax segment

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

def casts : Conversions := ⟨convert,id⟩

def nonempty : AluOp := .fsetp ⟨true,false,true,true⟩ Float.f32 false 1
def threshold : AluOp := .fsetp ⟨false,true,true,false⟩ Float.f32 false 1

def sanitize {α : Type} (op : AluOp → List α → α) (lit : Nat → α) (peak : α) : α :=
  op .selp [peak,lit 0,op nonempty [peak,lit 0xff800000]]

def chooseArgs {α : Type} (op : AluOp → List α → α) (lit : Nat → α)
    (delta keep replace : α) : List α :=
  [keep,replace,op threshold [delta,lit 0xc1000000]]

def emulated (k : Nat) : Bool := 16 ≤ k && k < 48 && 6 ≤ k%8

/-- The static kernel's peeled and repeated segments. -/
def layout (p : Bool) : Layout :=
  let peak := (if p then 1761 else 2731) - first p
  ⟨peak,peak + (if p then 6 else 14),2458,1588,2853,2456,2456,12,reg 787,
    if p then some groupMask else none,casts⟩

namespace Graph

def current (l : Layout) (p : Bool) := l.peak + (if p then 0 else 7)
def delta (l : Layout) := l.peak + 4
def factor (l : Layout) := l.peak + 9

def fma (cs : List Line) (k : Nat) : Nat := (occurrences cs (packed .fma))[k]?.getD cs.length

def cvt (op : Conversions) (cs : List Line) (k : Nat) : Nat := (occurrences cs op.instruction)[op.rank k]?.getD cs.length

def rank (k : Nat) : Nat := 2*((k-16)/8) + k%2

def rounding (cs : List Line) (k : Nat) : Nat := (occurrences cs (packed .add .rm))[rank k]?.getD cs.length

/-- The first polynomial pair also prepares the common additive constant. -/
def clip (cs : List Line) (k : Nat) := rounding cs k - (if rank k = 0 then 3 else 1)
def fraction (cs : List Line) (k : Nat) := rounding cs k + 3
def poly (cs : List Line) (k : Nat) := fma cs (64 + 3*rank k + 2)

/-- Compute once per shape. All later origin lookups share these split points. -/
def cuts (l : Layout) (cs : List Line) (p : Bool) : Std.HashSet Nat :=
  let common := [l.peak, current l p, l.offset] ++ (if p then [] else [delta l,factor l])
  let extra := ((List.range 64).filter emulated).flatMap fun k =>
    [clip cs k,rounding cs k,fraction cs k,poly cs k]
  let pinned := common ++ (occurrences cs (packed .fma)).take 64 ++ extra
  Std.HashSet.ofList pinned

def normalized (l : Layout) (cs : List Line) : Origin :=
  sanitize Origin.alu imm (result cs l.peak)

def select (l : Layout) (cs : List Line) : Origin → Origin → List Origin :=
  chooseArgs Origin.alu imm (result cs (delta l))

def pivot (l : Layout) (cs : List Line) (p : Bool) : Origin :=
  if p then normalized l cs else .alu .selp (select l cs (reg l.old) (normalized l cs))

def repeated (l : Layout) (cs : List Line) (t : Array Origin.Table) : Bool :=
  computes cs t (delta l) (single .mul)
    [reg l.scale,.alu (single .sub) [reg l.old,normalized l cs]] &&
  computes cs t (current l false) .selp (select l cs (reg l.old) (result cs l.peak)) &&
  result cs (factor l) == .source (factor l+1) (.reg l.factor) &&
  computes cs t (factor l) .selp (select l cs (imm 0x3f800000) (.approx .ex2 true [result cs (delta l)]))

def center (l : Layout) (cs : List Line) (p : Bool) (t : Array Origin.Table) : Bool :=
  computes cs t l.peak (pick 3) (l.inputs p) &&
  (if p then true else repeated l cs t) &&
  result cs (current l p) == .source (current l p + 1) (.reg l.saved) &&
  computes cs t l.offset (single .sub)
    [.alu .mov [imm 0],.alu (single .mul) [reg l.scale,pivot l cs p]]

def argument (l : Layout) (cs : List Line) (k : Nat) : List Origin :=
  let c := result cs l.offset
  [l.pairs k,l.vector,pair c c]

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

def column (l : Layout) (cs : List Line) (k : Nat) (t : Array Origin.Table) : Bool :=
  computes cs t (fma cs k) (packed .fma) (argument l cs k) &&
  (if emulated k then polynomial cs k t else true) &&
  computes cs t (cvt l.conversion cs k) l.conversion.instruction [probability cs k 1,probability cs k 0]

def valid (l : Layout) (cs : List Line) (p : Bool) : Bool :=
  let keep := cuts l cs p
  let t := Origin.tables keep.contains cs
  center l cs p t && (List.range 64).all (fun k => column l cs k t)

theorem checked {d : KDecoded} (h : decodeKernelText text = .ok d) (p : Bool) :
    valid (layout p) (code d p) p := by
  have hv : (decodeKernelText text).toOption.map (fun d =>
      [false,true].all (fun p => valid (layout p) (code d p) p)) =
      some true := by native_decide
  rw [h] at hv
  exact List.all_eq_true.mp (Option.some.inj hv) p (by cases p <;> simp)

end Graph

end Lachesis.FA4.Out.Softmax
