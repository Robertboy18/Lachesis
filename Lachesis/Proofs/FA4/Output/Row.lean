import Proofs.FA4.Output.Row.Normalize

/-!
# FA4 row error, independent of the execution

The only interface to the blocks is Steps. Final rounding is stated
separately so its input range is available before proving finiteness
of the output word. Choosing the actual magnitude of a finite half
column gives M = 0 or M ≥ 2⁻²⁴.
-/

namespace Lachesis.FA4.Out

open Online
open Finset (range)

variable {δ : Precision}

private theorem zero_column {B κ W Z l N U o R y : ℝ}
    (ha : Acc δ B 0 W N U l o) (ht : Totals B κ W Z l)
    (hR : |R-l⁻¹| ≤ 3.1/2^24*l⁻¹)
    (hy : |y-o*R| ≤ |o*R|/2^24 + 1/2^150) :
    |y| ≤ 65504 ∧ ∀ {out : ℝ}, |out-y| ≤ max (δ.unit*|y|) δ.absolute →
      (out = 0 ∨ 1/2^24 ≤ |out|) → |out-0| ≤ δ.absolute := by
  have hr : |R| ≤ 3 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) ht.range.1
    rw [one_div l] at h
    rw [abs_le] at hR ⊢
    constructor <;> linarith [show 0 < l⁻¹ from inv_pos.mpr (by linarith [ht.range.1])]
  have hu : U = 0 := le_antisymm (by simpa using ha.mass.2) ha.mass.1
  subst U
  have ho : |o| ≤ 1/2^136 := by linarith only [ha.size,ht.hu]
  have hp : |o*R| ≤ 3/2^136 := by
    rw [abs_mul]
    exact (mul_le_mul ho hr (abs_nonneg _) (by positivity)).trans (by norm_num)
  have h' : |y| ≤ 1/2^130 := by linarith only [hy,hp,abs_sub_abs_le_abs_sub y (o*R)]
  refine ⟨by linarith only [h'],?_⟩
  intro out hout gap
  rcases gap with rfl|h
  · simpa using δ.nonneg
  replace hout := hout.trans (max_le
    (by linarith only [h',mul_le_mul_of_nonneg_right δ.upper (abs_nonneg y)]) δ.ceiling)
  linarith only [h,h',hout,abs_sub_abs_le_abs_sub out y]

/-- For any block count B covering n keys, the final denominator
is in the domain of the two approximate instructions. Both error
bounds include the actual output rounding. -/
theorem row_bound {n B : Nat} {s v : Nat → ℝ} {κ M r l o O A L : ℝ}
    (h : Steps δ n s v κ M B 0 r l o) (hn : n ≤ 128*B)
    (hb : B ≤ 8192) (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : M = 0 ∨ δ.absolute ≤ M ∧ 1/2^104 ≤ M)
    (hm' : M ≤ 2^15) (hv : ∀ j < n, |v j| ≤ M)
    (hr : ∃ j < n, |r-s j| ≤ 80/2^24*κ)
    (hO : O = (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hA : A = (∑ k ∈ range n, (2:ℝ)^(s k)*|v k|) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hL : L = Real.log (∑ k ∈ range n, (2:ℝ)^(s k))) :
    (1/2 ≤ l ∧ l ≤ 2^29) ∧
    (∀ {g y k out : ℝ}, |g - Real.logb 2 l| ≤ 29*(5/2^24+4/2^48)+1/2^125 →
      |y-(r+g)| ≤ |r+g|/2^24 + 1/2^150 →
      |k-Real.log 2| ≤ 0.05/2^24 * Real.log 2 →
      |out-y*k| ≤ |y*k|/2^24 + 1/2^150 →
      |out-L| ≤ (1/2^13 + B/2^19 + κ/2^18) + |L|/2^22) ∧
    (∀ {R y : ℝ}, |R-l⁻¹| ≤ 3.1/2^24*l⁻¹ →
      |y-o*R| ≤ |o*R|/2^24 + 1/2^150 →
      |y| ≤ 65504 ∧ ∀ {out : ℝ}, |out-y| ≤ max (δ.unit*|y|) δ.absolute →
      (M = 0 → out = 0 ∨ 1/2^24 ≤ |out|) →
      |out-O| ≤ δ.error B κ A M) := by
  have hm₀ : 0 ≤ M := by rcases hm with h|⟨-,h⟩ <;> linarith
  obtain ⟨W,N,U,Z,ha,ht,ho,hN,hU,hL'⟩ := normalized h hn hb hk hu hm₀ hv hr hO hA hL
  refine ⟨ht.range,fun hg hy hk he => ht.finishL hg hy hk he hL',?_⟩
  intro R y hR hy
  rcases hm with rfl|hM
  · have h₀ := le_antisymm ho.2 ((abs_nonneg _).trans ho.1)
    rw [abs_nonpos_iff.mp (ho.1.trans ho.2),h₀,Precision.error,mul_zero,mul_zero,zero_add,zero_add]
    obtain ⟨h₁,h₂⟩ := zero_column ha ht hR hy
    exact ⟨h₁,fun h gap => h₂ h (gap rfl)⟩
  refine ⟨?_,fun hout _ => ht.finishO ha hM ho.1 hN hU hR hy hout⟩
  linarith only [ht.before_conversion ha hM ho.1 hN hU hR hy,ho.2,hm',
    mul_le_mul_of_nonneg_right ht.hu hm₀]

#print axioms row_bound

end Lachesis.FA4.Out
