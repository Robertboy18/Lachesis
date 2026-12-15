import Proofs.FA4Clc.Steer.Terms
import Proofs.Kit.Barriers.Split

/-!
# The signed and modular guards of the two remaining loops

Reason about the signed result of the actual word computation.
In particular there is no hypothesis about rounding a possibly
wrapped signed difference or about a positive number of keys.
-/

namespace Lachesis.FA4Clc.Proof

open Flow

private theorem rounding (ρ : Valuation) (x : Term) :
    -(2^24) ≤ toInt 32 ((FA4.countKeys x).eval ρ) ∧ toInt 32 ((FA4.countKeys x).eval ρ) ≤ 2^24 := by
  apply count_range
  change (if _ then 0 else 1 : Nat) ≤ 1
  split <;> decide

theorem range (ρ : Valuation) (z : Term) :
    -(2^24) ≤ toInt 32 ((raw z).eval ρ) ∧ toInt 32 ((raw z).eval ρ) ≤ 2^24 := by
  have h := signed_min ((FA4.countKeys (param 1)).eval ρ) ((FA4.countKeys z).eval ρ)
  change toInt 32 ((raw z).eval ρ) = _ at h
  have hx := rounding ρ (param 1)
  have hy := rounding ρ z
  omega

theorem less (x n : Nat) (hn : n < 2^31) (b : Bool) (ok : toInt 32 x < n ↔ b = true) :
    (AluOp.setp .lt 32 true).apply [x,n] = b.toNat := by
  have small : toInt 32 n = n := by
    simp only [toInt]
    split <;> omega
  change (if decide (toInt 32 x < toInt 32 n) then 1 else 0) = _
  rw [small]
  cases b <;> simp_all

theorem ne32 (x y : Nat) (b : Bool) (ok : x%2^32 ≠ y%2^32 ↔ b = true) :
    (AluOp.setp .ne 32 false).apply [x,y] = b.toNat := by
  change (if ((x%2^32 : Nat) : Int) != ((y%2^32 : Nat) : Int) then 1 else 0) = _
  cases b <;> simp_all
  omega

def upWord (u : Nat) := (AluOp.add 32).apply [u,1]
def negWord (x i : Nat) := (AluOp.add 32).apply [(AluOp.neg 32).apply [x],i]

theorem highBit {u : Nat} (h : 0 < (toInt 32 u).toNat) :
    u % 2^32 = (toInt 32 u).toNat ∧ (toInt 32 u).toNat < 2^31 := by
  simp only [toInt] at *
  split_ifs at * <;> omega

theorem stepWord (x i : Nat) : upWord (negWord x i) = negWord x (i+1) := by
  change ((_ + i) % 2^32 + 1) % 2^32 = (_ + (i+1)) % 2^32
  rw [Nat.mod_add_mod,Nat.add_assoc]

theorem inc_test {u i : Nat} (h : i < (toInt 32 u).toNat)
    (b : Bool) (ok : i+1 < (toInt 32 u).toNat ↔ b = true) :
    (AluOp.setp .ne 32 false).apply [upWord i,u] = b.toNat := by
  obtain ⟨eq,small⟩ := highBit (show 0 < (toInt 32 u).toNat by omega)
  apply ne32
  change ((i+1)%2^32)%2^32 ≠ _ ↔ _
  rw [← ok,Nat.mod_mod,Nat.mod_eq_of_lt (show i+1 < 2^32 by omega),eq]
  omega

/-- Three tests of the same unrolled index. The first compares the
incremented register to N-1, the second the old register to N-2, the
third a negative running count to the all-ones word. -/
theorem three {n i : Nat} (inside : i+1 < (toInt 32 n).toNat)
    (b : Bool) (ok : i+2 < (toInt 32 n).toNat ↔ b = true) :
    (AluOp.setp .ne 32 false).apply [upWord i,(AluOp.add 32).apply [n,4294967295]] = b.toNat ∧
    (AluOp.setp .ne 32 false).apply [i,(AluOp.add 32).apply [n,4294967294]] = b.toNat ∧
    (AluOp.setp .ne 32 false).apply [upWord (negWord n i),4294967295] = b.toNat := by
  obtain ⟨eq,small⟩ := highBit (show 0 < (toInt 32 n).toNat by omega)
  let q := (toInt 32 n).toNat
  have bound : q < 2^31 := small
  have atLeast : i+1 < q := inside
  have sub (k z : Nat) (hz : k+z = 2^32) (le : k ≤ q) : (n+z)%2^32 = q-k := by
    rw [←Nat.mod_add_mod, show n%2^32 = q from eq,
      show q+z = q-k+2^32 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  refine ⟨ne32 _ _ _ ?_,ne32 _ _ _ ?_,ne32 _ _ _ ?_⟩
  · change ((i+1)%2^32)%2^32 ≠ ((n+4294967295)%2^32)%2^32 ↔ _
    rw [← ok,Nat.mod_mod,Nat.mod_mod,sub 1 4294967295 rfl (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · change i%2^32 ≠ ((n+4294967294)%2^32)%2^32 ↔ _
    rw [← ok,Nat.mod_mod,sub 2 4294967294 rfl (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [stepWord]
    change ((ofInt 32 (-(n : Int)) + (i+1))%2^32)%2^32 ≠ _ ↔ _
    have e : (n : Int)%2^32 = q := by exact_mod_cast (show n%2^32 = q from eq)
    have nonzero : ¬(2: Int)^32 ∣ n := by rw [Int.dvd_iff_emod_eq_zero,e]; omega
    have diff : ofInt 32 (-(n : Int)) = 2^32-q := by
      rw [ofInt,Int.neg_emod,ite_eq_right nonzero,e]
      omega
    rw [← ok,diff,Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms three
end Lachesis.FA4Clc.Proof
