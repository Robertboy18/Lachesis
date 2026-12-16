import Proofs.FA4Clc.Output.Visits
import Proofs.FA4Clc.Steer.Counts
import Proofs.FA4.Flow.KeyRules

/-! # The unmasked loop cap -/

namespace Lachesis.FA4Clc.Proof.Work

open Front Flow Flow.Barriers.Walk
open FA4 (arg)

private theorem signed_adjust (z : Nat) :
    let sign := (AluOp.shr 32 false).apply [(AluOp.shr 32 true).apply [z,31],25]
    toInt 32 ((z+sign)%2^32) = toInt 32 z + if toInt 32 z < 0 then 127 else 0 := by
  intro sign
  have hz : -(2^31) ≤ toInt 32 z ∧ toInt 32 z < 2^31 := by
    unfold toInt; split <;> omega
  have hs : sign = if toInt 32 z < 0 then 127 else 0 := by
    change (ofInt 32 (toInt 32 z / 2^31) % 2^32) >>> 25 = _
    rw [show toInt 32 z/2^31 = if toInt 32 z < 0 then -1 else 0 by split <;> omega]
    split <;> decide
  rw [hs]
  simp only [toInt]
  split_ifs <;> omega

private theorem capped (z : Nat) :
    let sign := (AluOp.shr 32 false).apply [(AluOp.shr 32 true).apply [z,31],25]
    toInt 32 ((AluOp.max 32 true).apply
      [(AluOp.shr 32 true).apply [(z+sign)%2^32,7],0]) = max (toInt 32 z/128) 0 := by
  intro sign
  rw [signed_max,show toInt 32 0 = 0 from rfl]
  change max (toInt 32 (ofInt 32 (toInt 32 ((z+sign)%2^32)/128))) 0 = _
  rw [FA4.Cut.signed_word (by unfold toInt; split <;> omega),signed_adjust]
  split <;> omega

theorem cap_value (x : Int) (hx : -(2^31)+256 ≤ x ∧ x < 2^31) (ρ : Valuation) :
    toInt 32 ((limit (.lit (ofInt 32 x))).eval ρ) = max ((x-256)/128) 0 := by
  have h := capped ((ofInt 32 x+4294967040)%2^32)
  have hz : toInt 32 ((ofInt 32 x+4294967040)%2^32) = x-256 := by
    rw [show (4294967040 : Nat) = ofInt 32 (-256) from rfl,
      FA4.Cut.add_words,← Int.sub_eq_add_neg,FA4.Cut.signed_word (by omega)]
  exact h.trans (congrArg (fun y : Int => max (y/128) 0) hz)

end Lachesis.FA4Clc.Proof.Work
