import Proofs.FA4.Output.Row.Weight

/-!
# A block of the online reduction

The scaled reference and exact scaled scores are real numbers. P is
the probability before the storage conversion, p afterwards.
A masked column has zero mass in both sums, including in the tail
of a partial block. The error of a column can be summed with test
function 1 (denominator), V (numerator) or |V| (absolute product sum).
-/

namespace Lachesis.FA4.Out.Online

open Finset (range)

variable {δ : Precision} {n b : Nat} {s v P p : Nat → ℝ} {r κ M D ρ : ℝ}

structure Probabilities (δ : Precision) (n b : Nat) (s : Nat → ℝ) (r κ : ℝ) (P p : Nat → ℝ) : Prop where
  nonneg : ∀ k < 128, 0 ≤ P k
  columns : ∀ k < 128, if b+k < n then
      ∃ x : ℝ, x ≤ 8.001 ∧ |x - (s (b+k)-r)| ≤ (83*κ+1)/2^24 ∧
        |P k - (2:ℝ)^x| ≤ 0.000089 * (2:ℝ)^x + 1/2^125
    else P k = 0 ∧ p k = 0
  rounding : ∀ k < 128, |p k-P k| ≤ δ.unit*P k + δ.absolute

noncomputable def mass (n : Nat) (s : Nat → ℝ) (r : ℝ) (j : Nat) : ℝ :=
  if j < n then (2:ℝ)^(s j-r) else 0

/-- Sum a per-key relative error plus a floor against any test function.
Both weights vanish outside the active keys, where V needs no bound. -/
private theorem weighted {f g : Nat → ℝ} {ε δ : ℝ}
    (hd : 0 ≤ δ) (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M)
    (h : ∀ k < 128, if b+k < n then |f k-g k| ≤ ε*g k + δ else f k = 0 ∧ g k = 0) :
    |(∑ k ∈ range 128, f k*v (b+k)) - ∑ k ∈ range 128, g k*v (b+k)| ≤
      ε*(∑ k ∈ range 128, g k*|v (b+k)|) + 128*δ*M := by
  have hb (k : Nat) (hk : k ∈ range 128) :
      |f k*v (b+k)-g k*v (b+k)| ≤ ε*(g k*|v (b+k)|) + δ*M := by
    have hc := h k (Finset.mem_range.mp hk)
    split at hc
    next hj =>
      rw [← sub_mul,abs_mul]
      linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg (v (b+k))),
        mul_le_mul_of_nonneg_left (hv _ hj) hd]
    · rw [hc.1,hc.2,sub_self,abs_zero,zero_mul,mul_zero,zero_add]
      exact mul_nonneg hd hm
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans_eq ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  ring

namespace Probabilities

variable (h : Probabilities δ n b s r κ P p)
include h

theorem weighted_rounding (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    |(∑ k ∈ range 128, p k*v (b+k)) - ∑ k ∈ range 128, P k*v (b+k)| ≤
      δ.unit*(∑ k ∈ range 128, P k*|v (b+k)|) + 128*δ.absolute*M := by
  refine weighted (f := p) (g := P) (b := b) (ε := δ.unit) δ.nonneg hm hv ?_
  intro k hk
  have hc := h.columns _ hk
  split at hc
  next hj =>
    rw [ite_eq_left hj]
    linarith only [h.rounding k hk]
  next hj =>
    rw [ite_eq_right hj]
    exact hc.symm

theorem total :
    0 ≤ ∑ k ∈ range 128, P k ∧ (∑ k ∈ range 128, P k) ≤ 257*128 ∧
    (∑ k ∈ range 128, p k) ≤ (1+δ.unit)*(∑ k ∈ range 128, P k) + 64/2^24 := by
  have ub (k : Nat) (hk : k ∈ range 128) : P k ≤ 257 := by
    have hc := h.columns k (Finset.mem_range.mp hk)
    split at hc
    · obtain ⟨x,hx,-,hp⟩ := hc
      exact p_le hx hp
    · rw [hc.1]; norm_num
  refine ⟨Finset.sum_nonneg fun k hk => h.nonneg _ (Finset.mem_range.mp hk),
    (Finset.sum_le_sum ub).trans ?_,?_⟩
  · norm_num
  have hp := h.weighted_rounding (v := fun _ => 1) zero_le_one (by simp)
  simp only [abs_one,mul_one] at hp
  linarith only [(abs_le.mp hp).2,δ.ceiling]

theorem magnitude (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    let u := ∑ k ∈ range 128, P k*|v (b+k)|
    (0 ≤ u ∧ u ≤ (∑ k ∈ range 128, P k)*M) ∧
    (∑ k ∈ range 128, p k*|v (b+k)|) ≤ (1+δ.unit)*u + 64/2^24*M := by
  dsimp only
  refine ⟨⟨Finset.sum_nonneg fun k hk =>
    mul_nonneg (h.nonneg _ (Finset.mem_range.mp hk)) (abs_nonneg _),?_⟩,?_⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    by_cases hj : b+k < n
    · exact mul_le_mul_of_nonneg_left (hv _ hj) (h.nonneg _ hk')
    have hc := h.columns _ hk'
    rw [ite_eq_right hj] at hc
    rw [hc.1,zero_mul,zero_mul]
  · have hx := h.weighted_rounding (v := fun j => |v j|) hm (by simpa only [abs_abs] using hv)
    simp only [abs_abs] at hx
    linarith only [(abs_le.mp hx).2,mul_le_mul_of_nonneg_right δ.ceiling hm]

/-- Compare transported weights with exact shifted weights. The same
estimate applies to the denominator, numerator and absolute product sum. -/
theorem compare (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (ht : Transport D ρ)
    (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    |ρ*(∑ k ∈ range 128, P k*v (b+k)) -
        ∑ k ∈ range 128, mass n s (r+D) (b+k)*v (b+k)| ≤
      (0.000106+0.0000035*κ)*(∑ k ∈ range 128, mass n s (r+D) (b+k)*|v (b+k)|) + 128/2^50*M := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc ρ]
  refine (weighted (f := fun k => ρ*P k) (g := fun k => mass n s (r+D) (b+k)) (b := b)
    (ε := 0.000106+0.0000035*κ) (δ := 1/2^50)
    (by norm_num) hm hv ?_).trans_eq (by ring)
  intro k hk'
  have hc := h.columns k hk'
  unfold mass
  split at hc
  next hj =>
    obtain ⟨x,hx,hs,hp⟩ := hc
    rw [ite_eq_left hj,ite_eq_left hj,← sub_sub]
    exact ht.weight hk hu hx hs hp
  next hj =>
    simp only [ite_eq_right hj,hc.1,mul_zero,and_self]

end Probabilities

#print axioms weighted
#print axioms Probabilities.weighted_rounding
#print axioms Probabilities.magnitude
#print axioms Probabilities.compare

end Lachesis.FA4.Out.Online
