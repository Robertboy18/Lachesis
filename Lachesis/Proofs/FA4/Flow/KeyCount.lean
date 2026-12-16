import Proofs.FA4.Schedule
import Proofs.Kit.Flow.Terms

/-! # The signed key-block count before the first loop test -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

def countKeys (x : Term) : Term :=
  let sign := Term.binary (.shr 32 true) x (.lit 31)
  let hi := Term.binary (.shr 32 false) sign (.lit 25)
  let z := Term.binary (.add 32) x hi
  let q := Term.binary (.shr 32 true) z (.lit 7)
  let r := Term.binary (.and 32) z (.lit 4294967168)
  let odd := Term.binary (.setp .ne 32 false) x r
  let pos := Term.binary (.setp .gt 32 true) x (.lit 4294967295)
  let one := Term.ternary .selp (.lit 1) (.lit 0) (.binary (.and 1) pos odd)
  .binary (.add 32) q one

private theorem clear_low_seven {n : Nat} (hn : n < 2 ^ 32) :
    n &&& 4294967168 = n / 128 * 128 := by
  have hlo : (n &&& 4294967168) % 2 ^ 7 = 0 := by
    rw [Nat.and_mod_two_pow]
    simp
  have hhi : (n &&& 4294967168) >>> 7 = n >>> 7 := by
    rw [Nat.shiftRight_and_distrib]
    change n >>> 7 &&& (2 ^ 25 - 1) = n >>> 7
    apply Nat.and_two_pow_sub_one_of_lt_two_pow
    rw [Nat.shiftRight_eq_div_pow]
    omega
  simp only [Nat.shiftRight_eq_div_pow] at hhi
  omega

/-- The bias `(x >>s 31) >>u 25` each signed division by 128 adds first: 127 on a negative word, 0 otherwise. -/
theorem sign_bias (n : Nat) :
    (AluOp.shr 32 false).apply [(AluOp.shr 32 true).apply [n, 31], 25] = if toInt 32 n < 0 then 127 else 0 := by
  have hz : -(2^31) ≤ toInt 32 n ∧ toInt 32 n < 2^31 := by
    unfold toInt; split <;> omega
  change (ofInt 32 (toInt 32 n / 2^31) % 2^32) >>> 25 = _
  rw [show toInt 32 n / 2^31 = if toInt 32 n < 0 then -1 else 0 by split <;> omega]
  split <;> decide

/-- The same signed ceiling occurs on the key length and the causal
tile's right endpoint, which can be negative. -/
theorem count_keys (n : Nat) {ρ : Valuation} {x : Term} (h : x.eval ρ = n) (hw : n < 2^32) :
    (countKeys x).eval ρ = ofInt 32 ((toInt 32 n + 127) / 128) := by
  simp only [countKeys, Term.eval, h]
  have signed (a : Nat) (ha : a < 2 ^ 32) :
      toInt 32 a = if a < 2 ^ 31 then (a : Int) else (a : Int) - 2 ^ 32 := by
    simp only [toInt, Nat.mod_eq_of_lt ha, show 32 - 1 = 31 by decide]
  have hi : (AluOp.shr 32 false).apply [(AluOp.shr 32 true).apply [n, 31], 25] =
      if n < 2 ^ 31 then 0 else 127 := by
    rw [sign_bias,signed n hw]
    split_ifs <;> omega
  have hpos : Cmp.gt.on 32 true n 4294967295 = decide (n < 2 ^ 31) := by
    change decide ((-1 : Int) < toInt 32 n) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, signed n hw]
    split <;> omega
  have shift : Nat.min (7 % 2 ^ 32) 32 = 7 := by decide
  rw [hi]
  by_cases hp : n < 2 ^ 31
  · rw [ite_eq_left hp]
    have hz : (AluOp.add 32).apply [n, 0] = n := by
      change n % 2 ^ 32 = n
      exact Nat.mod_eq_of_lt hw
    rw [hz]
    have hmask : (AluOp.and 32).apply [n, 4294967168] = n / 128 * 128 := by
      change (n &&& 4294967168) % 2 ^ 32 = _
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left hw), clear_low_seven hw]
    rw [hmask]
    have hodd : Cmp.ne.on 32 false n (n / 128 * 128) = decide (n % 128 ≠ 0) := by
      have hr : n / 128 * 128 < 2 ^ 32 := by omega
      change (Int.ofNat (n % 2 ^ 32) != Int.ofNat ((n / 128 * 128) % 2 ^ 32)) = _
      rw [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hr]
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne, decide_eq_true_eq, Int.ofNat_eq_natCast]
      omega
    -- The zero-remainder case also covers a zero key length.
    by_cases hrem : n % 128 = 0 <;>
      simp [-Nat.reducePow, AluOp.apply, hpos, hodd, signed n hw, hp, hrem, shift, ofInt] <;> omega
  · rw [ite_eq_right hp]
    have hz : toInt 32 ((n + 127) % 2 ^ 32) = (n : Int) - 2 ^ 32 + 127 := by
      rw [signed _ (Nat.mod_lt _ (by decide))]
      split <;> omega
    simp [-Nat.reducePow, AluOp.apply, hpos, hz, signed n hw, hp, shift, ofInt]
    omega

end Lachesis.FA4
