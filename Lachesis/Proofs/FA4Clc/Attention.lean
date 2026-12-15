import Proofs.FA4Clc.Contract
import Proofs.Kit.Barriers.Phase.Board

/-! # Phase modes and control states for the causal kernel -/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol

inductive Cut
  | boot
  | outer (i u : Nat)
  | inner (i u : Nat)
  | exit
  deriving DecidableEq, Repr

/-- The non-transfer count also specifies each ordinary init operand. -/
def mode : LocalWord → Mode
  | .bar id =>
    if id = 0 then .bar 0 512
    else if id = 2 then .bar 416 416 else .bar 64 64
  | .mb b =>
    if b = 2336 then .transfer 1 16
    else if b = 2344 then .mb 512
    else if b < 16 ∨ 32 ≤ b ∧ b < 56 then .transfer 2 16384
    else .mb (if b < 96 then 1 else if b < 112 then 256 else if b < 128 then 4
      else if b < 160 then 1 else if b < 224 then 128 else 32)

theorem valid (w : LocalWord) : (mode w).Valid := by
  cases w <;> simp only [mode] <;> split_ifs <;> simp [Mode.Valid]

end Lachesis.FA4Clc.Proof
