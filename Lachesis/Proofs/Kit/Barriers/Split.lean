import Proofs.Kit.Flow.Terms

/-!
# Signed loop cuts

Bound the count even when the inputs of an earlier add have wrapped.
A signed split after a mandatory first iteration is useful when a masked
body and a plain body implement the same protocol word sequence.
-/

namespace Lachesis.Flow

theorem signed_min (x y : Nat) :
    toInt 32 ((AluOp.min 32 true).apply [x,y]) = min (toInt 32 x) (toInt 32 y) := by
  change toInt 32 (if decide (toInt 32 y < toInt 32 x) then y % 2^32 else x % 2^32) = _
  split_ifs <;> simp [toInt] at * <;> split_ifs at * <;> omega

theorem signed_max (x y : Nat) :
    toInt 32 ((AluOp.max 32 true).apply [x,y]) = max (toInt 32 x) (toInt 32 y) := by
  change toInt 32 (if decide (toInt 32 x < toInt 32 y) then y % 2^32 else x % 2^32) = _
  split_ifs <;> simp [toInt] at * <;> split_ifs at * <;> omega

theorem shift_seven (x : Nat) :
    let z := toInt 32 ((AluOp.shr 32 true).apply [x,7]);
    -(2^24) ≤ z ∧ z < 2^24 := by
  change let z := toInt 32 (ofInt 32 (toInt 32 x / 128));
         -(2^24) ≤ z ∧ z < 2^24
  simp only [toInt, ofInt]
  split_ifs <;> omega

theorem count_range (x y : Nat) (hy : y ≤ 1) :
    let z := toInt 32 ((AluOp.add 32).apply [(AluOp.shr 32 true).apply [x,7],y]);
    -(2^24) ≤ z ∧ z ≤ 2^24 := by
  have h := shift_seven x
  generalize (AluOp.shr 32 true).apply [x,7] = w at *
  change let z := toInt 32 ((w+y)%2^32);
         -(2^24) ≤ z ∧ z ≤ 2^24
  simp only [toInt] at *
  split_ifs at * <;> omega

/-- Count a peeled loop with two residual pieces. Neither a positive
count nor a non-overflow premise on the original inputs is required. -/
theorem split_after_first (n x : Nat) (hn : -(2^24) ≤ toInt 32 n ∧ toInt 32 n ≤ 2^24) :
    let left := (AluOp.add 32).apply [n,4294967295]
    let cap := (AluOp.max 32 true).apply [(AluOp.shr 32 true).apply [x,7],0]
    let a := (AluOp.sub 32).apply [left,cap]
    let b := (AluOp.min 32 true).apply [left,cap]
    1 + (toInt 32 a).toNat + (toInt 32 b).toNat = max 1 (toInt 32 n).toNat ∧
    max 1 (toInt 32 n).toNat ≤ 2^24 := by
  intro left cap a b
  have hl : toInt 32 left = toInt 32 n - 1 := by
    change toInt 32 ((n+4294967295)%2^32) = _
    simp only [toInt] at *
    split_ifs at * <;> omega
  have hc : 0 ≤ toInt 32 cap ∧ toInt 32 cap < 2^24 := by
    unfold cap
    rw [signed_max, show toInt 32 0 = 0 from rfl]
    have h := shift_seven x
    omega
  have ha : toInt 32 a = toInt 32 left - toInt 32 cap := by
    change toInt 32 (ofInt 32 ((left : Int) - cap)) = _
    clear_value left cap
    simp only [toInt,ofInt] at *
    split_ifs at * <;> omega
  have hb := signed_min left cap
  change toInt 32 b = _ at hb
  omega

#print axioms split_after_first
end Lachesis.Flow
