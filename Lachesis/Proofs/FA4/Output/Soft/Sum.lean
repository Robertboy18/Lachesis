import Proofs.FA4.Output.Soft.Window

/-!
# The row sum

Fold four interleaved chains of packed pairs. The repeated path seeds the
first chain with the previous sum times the very same correction factor.
Only after combining all four chains are the low and high lanes added.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Flow.Origin (Refines Gives result computes)
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)

namespace Sum

def chain {α : Type} (op : AluOp → List α → α) (p : Bool) (seed : α)
    (pairs : Nat → α) (a : Nat) : Nat → α
  | 0 => if !p && a == 0 then op (packed .add) [seed,pairs a] else pairs a
  | j+1 => op (packed .add) [chain op p seed pairs a j,pairs (4*(j+1)+a)]

def inputs {α : Type} (op : AluOp → List α → α) (p : Bool) (seed : α) (pairs : Nat → α) : List α :=
  let z := fun a => chain op p seed pairs a 15
  [op (packed .add) [z 0,z 1],op (packed .add) [z 2,z 3]]

def initial {α : Type} (op : AluOp → List α → α) (prev factor zero : α) : α :=
  op (.pack 32) [op (single .mul) [prev,factor],zero]

end Sum

def RowSum (peel : Bool) (prev factor : Nat) (P : Nat → Nat) (sum : Nat) : Prop :=
  let seed := Sum.initial AluOp.image {prev} {factor} {0}
  let pairs := fun k => ({cat 32 (P (2*k+1)) (P (2*k))} : Set Nat)
  ∃ z, z ∈ (packed .add).image (Sum.inputs AluOp.image peel seed pairs) ∧
    (single .add).gives [element z 0,element z 1] sum

namespace Sum

def registers (op : Conversions) (cs : List Line) (k : Nat) : Nat × Nat :=
  match cs[Graph.cvt op cs k]? with
    | some (_,.alu _ _ [.reg high,.reg low]) => (low,high)
    | _ => (0,0)

def saved (d : KDecoded) (op : Conversions) (cs : List Line) (start span wait k : Nat) : Bool :=
  let v := registers op cs k
  let j := Graph.cvt op cs k
  j ≤ span && (cs[j]?.any fun l => match l.2 with
    | .alu _ _ as => as == [.reg v.2,.reg v.1]
    | _ => false) &&
  Tape.untouched d.body (start+j) wait [v.1,v.2]

def onTape (op : Conversions) (cs : List Line) (k : Nat) : Origin :=
  let v := registers op cs k
  pair (reg v.1) (reg v.2)

def seed (l : Layout) : Origin := initial Origin.alu (reg l.prev) (reg l.factor) (.alu .mov [imm 0])

def endArgs (cs : List Line) (len : Nat) : List Origin :=
  let z := result cs (len-3)
  [.part z 0 32,.part z 32 32]

def checked (d : KDecoded) (p : Bool) (l : Layout) (cs red : List Line)
    (start span wait len : Nat) : Bool :=
  let t := Origin.tables (fun j => j == len-3) red
  (List.range 64).all (saved d l.conversion cs start span wait) &&
  Tape.untouched d.body (start+(Graph.current l p+1)) (wait+len) [l.saved] &&
  (p || (Tape.untouched d.body start wait [l.prev] &&
    Tape.untouched d.body (start+(Graph.factor l+1)) wait [l.factor] &&
    Tape.untouched d.body (start+(Graph.factor l+1)) (wait+len) [l.factor] &&
    computes red t 1 (single .mul) [reg l.prev,reg l.factor])) &&
  computes red t (len-3) (packed .add) (inputs Origin.alu p (seed l) (onTape l.conversion cs)) &&
  computes red t (len-1) (single .add) (endArgs red len) &&
  result red (len-1) == .source len (.reg l.sum)

theorem valid {d : KDecoded} (hd : decodeKernelText text = .ok d) (p : Bool) :
    checked d p (layout p) (code d p) (reduction d p) (first p) (width p) (waitPC p) (length p) := by
  have h : (decodeKernelText text).toOption.map (fun d => [false,true].all (fun p =>
      checked d p (layout p) (code d p) (reduction d p) (first p) (width p) (waitPC p) (length p))) =
      some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) p (by cases p <;> simp)

end Sum

end Lachesis.FA4.Out.Softmax
