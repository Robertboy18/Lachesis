import Proofs.FA4.Output.Cubic.Lane
import Proofs.FA4.Output.Cubic.Polynomial
import Proofs.Kit.Value.Round.Arithmetic
import Proofs.Kit.Value.Splice.Fields

/-!
# Rounded Horner evaluation

Compare to the exact cubic at the original fraction, before rounding
that fraction. Each multiply-add inherits the preceding error times
a factor at most one, pays one unit for the rounded fraction and
at most three for its own rounding. The output is in [1,2), so its
exponent field is the one the integer splice expects.
-/

namespace Lachesis.FA4.Out.Cubic

open Lachesis.Float (f32 f32_fma f32_zero_of_tiny)
open Softmax (single horner_zero)

variable {a b f c y : Nat} {x : ℝ}

private theorem stage {A δ : ℝ} (h : (single .fma).gives [a,f,c] y)
    (ha : (f32.ex false a).fin = true) (hf : (f32.ex false f).fin = true)
    (hc : (f32.ex false c).fin = true)
    (hx : |x| ≤ 1) (hfx : |val f32 f - x| ≤ 1/2^24)
    (ha' : |val f32 a| ≤ 1) (hc' : |val f32 c| ≤ 1)
    (he : |val f32 a - A| ≤ δ/2^24) :
    (f32.ex false y).fin = true ∧
    |val f32 y - (A*x + val f32 c)| ≤ (δ+4)/2^24 ∧
    (1 < val f32 a * val f32 f + val f32 c → 1-1/2^24 < val f32 y) := by
  let t := val f32 a * val f32 f + val f32 c
  have ht : |t| ≤ 3 := by
    have hu : |val f32 f| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub (val f32 f) x]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul ha' hu (abs_nonneg _) zero_le_one]
  obtain ⟨hy,hr⟩ := f32_fma h ha hf hc (ht.trans (by norm_num))
  change |val f32 y - t| ≤ max (|t|/2^24) (1/2^150) at hr
  refine ⟨hy,?_,?_⟩
  · have h₁ : |val f32 y - t| ≤ 3/2^24 :=
      hr.trans (max_le (by linarith) (by norm_num))
    have h₂ : |t - (A*x + val f32 c)| ≤ 1/2^24 + δ/2^24 := by
      rw [show t - (A*x + val f32 c) =
        val f32 a * (val f32 f - x) + (val f32 a - A) * x by unfold t; ring]
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha' |>.trans hfx)
        (mul_le_of_le_one_right (abs_nonneg _) hx |>.trans he)
    exact (abs_sub_le _ t _).trans (by linarith)
  · intro hp
    change 1 < t at hp
    rw [abs_of_pos (by linarith : 0 < t),max_eq_left (by linarith),abs_le] at hr
    linarith [hr.1]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem horner (hx : 0 ≤ x) (hu : x ≤ 1)
    (hw : f < 2^32) (hf : (f32.ex false f).fin = true)
    (hr : |val f32 f - x| ≤ max (x/2^24) (1/2^150))
    (ha : (single .fma).gives [0x3d9df09d,f,0x3e6906a4] a)
    (hb : (single .fma).gives [a,f,0x3f31f519] b)
    (hy : (single .fma).gives [b,f,0x3f800000] y) :
    (f32.ex false y).fin = true ∧ 1 - 1/2^24 < val f32 y ∧ val f32 y < 2 ∧
      |val f32 y - (2:ℝ)^x| ≤ 0.000089 * (2:ℝ)^x := by
  obtain ⟨h₁,h₂,h₃⟩ := coefficients
  have h₄ : val f32 0x3f800000 = 1 := by
    norm_num [val,Float.Ex.toRat,show f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) from rfl]
  have h₅ := (abs_of_nonneg hx).trans_le hu
  have h₆ := mul_le_of_le_one_left hx hu
  have hfx : |val f32 f - x| ≤ 1/2^24 := hr.trans (max_le (by linarith) (by norm_num))
  let A := val f32 0x3d9df09d * x + val f32 0x3e6906a4
  let B := A * x + val f32 0x3f31f519
  have hA : 0 ≤ A ∧ A ≤ 0.305 := by
    unfold A; rw [h₁,h₂]; constructor <;> linarith
  have hB : 0.69 ≤ B ∧ B ≤ 0.9999 := by
    unfold B A; rw [h₁,h₂,h₃]
    constructor <;> linarith [mul_nonneg hx hx]
  obtain ⟨ha',hea,_⟩ := stage (A := val f32 0x3d9df09d) (δ := 0) ha rfl hf rfl h₅ hfx
    (by rw [h₁]; norm_num) (by rw [h₂]; norm_num) (by simp)
  change |val f32 a - A| ≤ (0+4)/2^24 at hea
  have ua : |val f32 a| ≤ 1 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hea]
  obtain ⟨hb',heb,_⟩ := stage hb ha' hf rfl h₅ hfx ua (by rw [h₃]; norm_num) hea
  change |val f32 b - B| ≤ (0+4+4)/2^24 at heb
  have ub : |val f32 b| ≤ 1 := by rw [abs_le]; constructor <;> linarith [abs_le.mp heb]
  obtain ⟨hy',hey,hl⟩ := stage hy hb' hf rfl h₅ hfx ub (by rw [h₄]; norm_num) heb
  rw [h₄] at hey hl
  change |val f32 y - poly x| ≤ (0+4+4+4)/2^24 at hey
  refine ⟨hy',?_,?_,?_⟩
  · rcases le_or_gt (val f32 f) 0 with hz|hz
    · have hm : |val f32 f| < 1 / 2^149 := by
        rw [abs_of_nonpos hz]
        rcases le_max_iff.mp hr with h|h <;> linarith [abs_le.mp h]
      rw [horner_zero (f32_zero_of_tiny hw hf hm) ha hb hy,h₄]
      norm_num
    · exact hl (by linarith [mul_pos (by linarith [abs_le.mp heb] : 0 < val f32 b) hz])
  · have hh : poly x ≤ 0.9999*1+1 := by
      exact add_le_add_left (mul_le_mul hB.2 hu hx (by norm_num)) _
    linarith [abs_le.mp hey]
  · have hbase : (1:ℝ) ≤ 2^x := Real.one_le_rpow (by norm_num) hx
    exact (abs_sub_le _ (poly x) _).trans (by linarith [polynomial_error hx hu])

#print axioms horner

end Lachesis.FA4.Out.Cubic
