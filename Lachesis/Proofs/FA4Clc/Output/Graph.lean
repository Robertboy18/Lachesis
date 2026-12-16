import Proofs.FA4Clc.Output.Mask
import Proofs.FA4.Output.PV.Pack

/-!
# The three causal score paths

Each path uses the same maximum, probability polynomial and register
reduction. The two masked paths construct different shift distances.
These tests are on the decoded instructions, including all 64 pairs.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow FA4.Out.Softmax

inductive Stage
  | peel | masked | plain
  deriving DecidableEq

namespace Stage

def pick (s : Stage) (p m r : Nat) := match s with
  | .peel => p
  | .masked => m
  | .plain => r

def first (s : Stage) := s == .peel
def start (s : Stage) := s.pick 1451 2859 4273
def span (s : Stage) := s.pick 2681 4095 5048 - s.start
def wait (s : Stage) := s.pick 2697 4110 5063
def len (s : Stage) : Nat := if s.first then 130 else 134
def store (s : Stage) (j : Nat) := s.pick 2647 4061 5014 + 9*j + (if j = 3 then 4 else 0) - s.start

def scores (s : Stage) (d : KDecoded) : List Flow.Line := (d.body.drop s.start).take s.span
def reduce (s : Stage) (d : KDecoded) : List Flow.Line := (d.body.drop s.wait).take s.len

def row : Origin :=
  .alu (.or 32) [.alu (.or 32) [.alu (.and 32) [reg 1047,imm 127],reg 1046],
    .alu (.shl 32) [reg 1057,imm 8]]

def group (p : Bool) (u : Nat) : Origin :=
  let m := Mask.limit Origin.alu imm p (reg 4) (reg 5)
    (if p then row else reg 2755) (reg (if p then 1078 else 2770))
  .alu (.shr 32 false) [.alu .mov [imm 0xffffffff],Mask.distance Origin.alu imm p u m]

/-- Within each group of 16 pairs the polynomial pairs are converted
first. Each pack consumes the second conversion as its low word. -/
def rank (k : Nat) : Nat :=
  if 16 ≤ k && k < 48 then
    16*(k/16) + (if emulated k then 2*(k%16/8) else 4+6*(k%16/8)+2*(k%8/2)) + (1-k%2)
  else k ^^^ 1

def cast : Conversions :=
  ⟨.fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false,rank⟩

def spec (s : Stage) : Layout :=
  let peak := s.pick 2053 3454 4471 - s.start
  let a := s.pick 1043 2759 4454
  ⟨peak,peak + (if s.first then 6 else 18),s.pick 0 2758 4453,1870,s.pick 0 3566 4863,
   2746,2746,a,if s.first then reg 1044 else pair (reg a) (reg a),
   if s == .plain then none else some (group s.first),cast⟩

def check (d : KDecoded) (s : Stage) :=
  let cs := s.scores d
  Tape.straight d.body s.start s.span && Tape.straight d.body s.wait s.len &&
  Graph.valid s.spec cs s.first && packing cast cs s.store &&
  Sum.checked d s.first s.spec cs (s.reduce d) s.start s.span s.wait s.len

theorem checked {d : KDecoded} (hd : decodeKernelText text = .ok d) (s : Stage) : check d s := by
  have h : (decodeKernelText text).toOption.map (fun d =>
      [.peel,.masked,.plain].all (check d)) = some true := by native_decide
  exact List.all_eq_true.mp (FA4.of_decode h hd) s (by cases s <;> simp)

#print axioms checked
end Stage
end Lachesis.FA4Clc.Proof
