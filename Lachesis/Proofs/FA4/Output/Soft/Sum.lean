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

def registers (cs : List Line) (k : Nat) : Nat × Nat :=
  match cs[Graph.cvt cs k]? with
    | some (_,.alu _ _ [.reg high,.reg low]) => (low,high)
    | _ => (0,0)

def saved (d : KDecoded) (p : Bool) (k : Nat) : Bool :=
  let cs := code d p
  let v := registers cs k
  let j := Graph.cvt cs k
  j ≤ width p && (cs[j]?.any fun l => match l.2 with
    | .alu _ _ as => as == [.reg v.2,.reg v.1]
    | _ => false) &&
  Tape.untouched d.body (first p+j) (waitPC p) [v.1,v.2]

def onTape (cs : List Line) (k : Nat) : Origin :=
  let v := registers cs k
  pair (reg v.1) (reg v.2)

def seed : Origin := initial Origin.alu (reg 2456) (reg 2853) (.alu .mov [imm 0])

def packedAt (p : Bool) := length p - 3

def endArgs (cs : List Line) (p : Bool) : List Origin :=
  let z := result cs (packedAt p)
  [.part z 0 32,.part z 32 32]

def checked (d : KDecoded) (p : Bool) : Bool :=
  let cs := reduction d p
  let t := Origin.tables (fun j => j == packedAt p) cs
  (List.range 64).all (saved d p) &&
  Tape.untouched d.body (first p+(Graph.current p+1)) (waitPC p+length p) [1588] &&
  (p || (Tape.untouched d.body (first p) (waitPC p) [2456] &&
    Tape.untouched d.body (first p+(Graph.factor+1)) (waitPC p) [2853] &&
    Tape.untouched d.body (first p+(Graph.factor+1)) (waitPC p+length p) [2853] &&
    computes cs t 1 (single .mul) [reg 2456,reg 2853])) &&
  computes cs t (packedAt p) (packed .add) (inputs Origin.alu p seed (onTape (code d p))) &&
  computes cs t (length p-1) (single .add) (endArgs cs p) &&
  result cs (length p-1) == .source (length p) (.reg 2456)

theorem valid {d : KDecoded} (hd : decodeKernelText text = .ok d) (p : Bool) : checked d p := by
  have h : (decodeKernelText text).toOption.map (fun d => [false,true].all (checked d)) =
      some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) p (by cases p <;> simp)

end Sum

end Lachesis.FA4.Out.Softmax
