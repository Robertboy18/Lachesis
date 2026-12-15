import Proofs.FA4.Output.Statement
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The cubic in FA4's software exponential

At K:2437–2447, three FMAs evaluate a cubic on a fraction. The Taylor
polynomials bounding the exponential below leave polynomial inequalities
on the whole unit interval. To prove each, divide the difference by a
product of squares with zeros near the tight points, also using
`1-x` at the right boundary. The quotient has positive coefficients.
The remainder needs at most one more square. `linarith` verifies
both the identities and the signs of the coefficients.
There are no subdivisions or floating-point samples.
-/

namespace Lachesis.FA4.Out.Cubic

open Lachesis.Float (f32)

/-- K:2437–2447 with no intermediate roundings. -/
noncomputable def poly (x : ℝ) : ℝ :=
  ((val f32 0x3d9df09d * x + val f32 0x3e6906a4) * x + val f32 0x3f31f519) * x + 1

theorem coefficients :
    val f32 0x3d9df09d = 10350749 / 134217728 ∧
    val f32 0x3e6906a4 = 3817897 / 16777216 ∧
    val f32 0x3f31f519 = 11662617 / 16777216 := by
  norm_num [val, Float.Ex.toRat,
    show f32.ex false 0x3d9df09d = .num false 10350749 1 (-27) from rfl,
    show f32.ex false 0x3e6906a4 = .num false 15271588 1 (-26) from rfl,
    show f32.ex false 0x3f31f519 = .num false 11662617 1 (-24) from rfl]

set_option maxHeartbeats 1000000 in
theorem polynomial_error {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    |poly x - (2:ℝ)^x| ≤ 0.00008764 * (2:ℝ)^x := by
  have hl := abs_le.mp Real.log_two_near_10
  have hlo : (0.69314718:ℝ) ≤ Real.log 2 := by linarith [hl.1]
  have hhi : Real.log 2 ≤ 0.69314719 := by linarith [hl.2]
  obtain ⟨h₁,h₂,h₃⟩ := coefficients
  rw [poly,h₁,h₂,h₃,Real.rpow_def_of_pos (by norm_num),abs_le]
  constructor
  · have ht := (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hhi hx)).trans
      (Real.exp_bound' (by positivity) (by linarith) (by decide : 0 < 8))
    norm_num [Finset.sum_range_succ,Nat.factorial] at ht
    have h (i : ℕ) : 0 ≤ x^i * (1-x) * (x-0.4475)^2 :=
      mul_nonneg (mul_nonneg (pow_nonneg hx i) (sub_nonneg.mpr hu)) (sq_nonneg _)
    linarith only [ht,h 0,h 1,h 2,h 3,h 4,h 5,hx,hu,mul_nonneg hx (sub_nonneg.mpr hu)]
  · have ht := (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 0.69314718 * x) 8).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlo hx))
    norm_num [Finset.sum_range_succ,Nat.factorial] at ht
    have h (i : ℕ) : 0 ≤ x^i * ((x-0.1008)*(x-0.8297))^2 :=
      mul_nonneg (pow_nonneg hx i) (sq_nonneg _)
    linarith only [ht,h 0,h 1,h 2,h 3,sq_nonneg (x-0.1),hx,pow_nonneg hx 2,pow_nonneg hx 3]

#print axioms polynomial_error

end Lachesis.FA4.Out.Cubic
