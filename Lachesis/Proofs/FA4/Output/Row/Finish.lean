import Proofs.FA4.Output.Row.Accumulate
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Finishing a row at its last saved reference

W is the sum of the computed f32 weights after later rescalings, Z the
exact weight sum shifted to this reference, l the computed denominator.
Both output estimates use the same bound on l relative to Z.
-/

namespace Lachesis.FA4.Out.Online

structure Totals (B κ W Z l : ℝ) : Prop where
  hb : 1 ≤ B
  hu : B ≤ 8192
  hk : 0 ≤ κ
  hk' : κ ≤ 2^10
  hz : 0.996 ≤ Z
  hw : W ≤ 257 * 2^20
  he : |W-Z| ≤ (0.000106+0.0000035*κ)*Z + 1/2^30
  hl : |l-W| ≤ 22*B/2^24*W + 1/2^110

namespace Totals

variable {B κ W Z l : ℝ}

private theorem weights (h : Totals B κ W Z l) : 0.996*Z ≤ W ∧ W ≤ 1.004*Z := by
  have hκ := mul_le_mul_of_nonneg_right h.hk' (by linarith only [h.hz] : 0 ≤ Z)
  have he : |W-Z| ≤ 0.004*Z := by linarith only [hκ,h.he,h.hz]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

private theorem denominator (h : Totals B κ W Z l) : 0.989*W ≤ l ∧ l ≤ 1.011*W := by
  have hw : 0.99 ≤ W := by linarith only [h.weights.1,h.hz]
  have hb := mul_le_mul_of_nonneg_right h.hu (by linarith only [hw] : 0 ≤ W)
  have hl : |l-W| ≤ 0.011*W := by linarith only [hb,h.hl,hw]
  constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2]

private theorem lower (h : Totals B κ W Z l) : 0.985 * Z ≤ l :=
  by linarith only [h.denominator.1,h.weights.1,h.hz]

theorem range (h : Totals B κ W Z l) : 1/2 ≤ l ∧ l ≤ 2^29 := by
  constructor
  · linarith only [h.lower,h.hz]
  · linarith only [h.denominator.2,h.hw]

private theorem discrepancy (h : Totals B κ W Z l) :
    |l-Z| ≤ (0.000108 + 0.0000035*κ + 0.00000132*B) * Z := by
  have hB : 0 ≤ B := by linarith only [h.hb]
  have hz : 0 ≤ Z := by linarith only [h.hz]
  have hw := mul_le_mul_of_nonneg_left h.weights.2 hB
  refine (abs_sub_le l W Z).trans ?_
  linarith only [hw,h.hl,h.he,h.hz,mul_nonneg hB hz]

/-! ## The log-sum-exp -/

private theorem log_gap (h : Totals B κ W Z l) :
    |Real.log l - Real.log Z| ≤ 1.02 * (0.000108 + 0.0000035*κ + 0.00000132*B) := by
  let E := 0.000108 + 0.0000035*κ + 0.00000132*B
  have he : 0 ≤ E := by unfold E; linarith only [h.hb,h.hk]
  have hz : 0 < Z := by linarith only [h.hz]
  have hl : 0 < l := by linarith only [h.range.1]
  have hg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hs : x-y ≤ E*Z) (hd : Z ≤ 1.02*y) :
      Real.log x - Real.log y ≤ 1.02*E := by
    rw [← Real.log_div hx.ne' hy.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hy]
    linarith only [hs,mul_le_mul_of_nonneg_left hd he]
  rw [abs_sub_le_iff]
  exact ⟨hg l Z hl hz (abs_sub_le_iff.mp h.discrepancy).1 (by linarith),
    hg Z l hz hl (abs_sub_le_iff.mp h.discrepancy).2 (by linarith only [h.lower,hz])⟩

private theorem rescale_log {q t y k out : ℝ} (hq : 0 < q) (hu : q ≤ 1)
    (hfma : |y - t| ≤ |t|/2^24 + 1/2^150)
    (hln : |k - q| ≤ 0.05/2^24 * q)
    (hmul : |out-y*k| ≤ |y*k|/2^24 + 1/2^150) :
    |out - t*q| ≤ 3/2^24*|t*q| + 1/2^140 := by
  have hf : |y*q - t*q| ≤ |t*q|/2^24 + 1/2^150 := by
    rw [← sub_mul,abs_mul,abs_mul,abs_of_pos hq]
    linarith only [mul_le_mul_of_nonneg_right hfma hq.le,hu]
  have hk : |y*k - y*q| ≤ 0.05/2^24*|y*q| := by
    rw [← mul_sub,abs_mul,abs_mul,abs_of_pos hq]
    linarith only [mul_le_mul_of_nonneg_left hln (abs_nonneg y)]
  refine (abs_sub_le out (y*q) (t*q)).trans ?_
  linarith only [hmul,hf,hk,abs_sub_le out (y*k) (y*q),abs_nonneg (t*q),
    abs_sub_abs_le_abs_sub (y*q) (t*q),abs_sub_abs_le_abs_sub (y*k) (y*q)]

/-- Approximate log base two, the final FMA, then the rounded conversion
to natural logarithms. The allowance relative to L covers cancellation
between the saved reference and the logarithm. -/
theorem finishL (h : Totals B κ W Z l) {g r y k out L : ℝ}
    (hlog : |g - Real.logb 2 l| ≤ 29*(5/2^24+4/2^48)+1/2^125)
    (hfma : |y - (r+g)| ≤ |r+g|/2^24 + 1/2^150)
    (hln : |k - Real.log 2| ≤ 0.05/2^24 * Real.log 2)
    (hmul : |out-y*k| ≤ |y*k|/2^24 + 1/2^150)
    (hex : L = Real.log 2 * r + Real.log Z) :
    |out-L| ≤ (1/2^13 + B/2^19 + κ/2^18) + |L|/2^22 := by
  have hq : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu : Real.log 2 ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans_eq (by norm_num)
  have ht : |(r+g)*Real.log 2 - (Real.log 2 * r + Real.log l)| ≤ 0.000009 := by
    rw [show (r+g)*Real.log 2 - (Real.log 2 * r + Real.log l) =
        (g-Real.logb 2 l)*Real.log 2 by
      rw [← Real.log_div_log,sub_mul,div_mul_cancel₀ _ hq.ne']; ring,abs_mul,abs_of_pos hq]
    exact (mul_le_mul hlog hu hq.le (by positivity)).trans (by norm_num)
  have he : |(r+g)*Real.log 2-L| ≤ 0.00012 + 0.0000036*κ + 0.0000014*B := by
    rw [hex]
    refine (abs_sub_le _ (Real.log 2 * r + Real.log l) _).trans ?_
    rw [add_sub_add_left_eq_sub]
    linarith only [ht,h.log_gap,h.hk,h.hb]
  refine (abs_sub_le out ((r+g)*Real.log 2) L).trans ?_
  linarith only [he,rescale_log hq hu hfma hln hmul,
    abs_sub_abs_le_abs_sub ((r+g)*Real.log 2) L,abs_nonneg L,h.hk,h.hb]

/-! ## The value output -/

section

variable (h : Totals B κ W Z l) {M O A N U o R y : ℝ}
  (ha : Acc B M W N U l o) (hM : 1/2^24 ≤ M) (hO : |O| ≤ A)
  (hN : |N-O*Z| ≤ (0.000106+0.0000035*κ)*(A*Z) + 1/2^30*M)
  (hU : U ≤ 1.004*(A*Z) + 1/2^30*M)
  (hR : |R-l⁻¹| ≤ 3.1/2^24*l⁻¹)
  (hy : |y-o*R| ≤ |o*R|/2^24 + 1/2^150)

include h ha hM hO hN hU

/-- Both the numerator discrepancy and the denominator error times |O|
are charged to A. The additive per-key terms retain M. -/
private theorem ratio :
    |o/l-O| ≤ (0.00074 + 0.0000072*(κ+B))*A + 0.00000451*B*M +
      min (18/2^39) (0.00054*A) := by
  have hl : 0 < l := by linarith only [h.range.1]
  have hm : 0 ≤ M := by linarith only [hM]
  have hb : 0 ≤ B := by linarith only [h.hb]
  have hA := (abs_nonneg _).trans hO
  have hw : W ≤ 1.02*l := by linarith only [h.denominator.1,hl]
  have hz : A*Z ≤ 1.02*A*l := by
    linarith only [mul_le_mul_of_nonneg_left (show Z ≤ 1.02*l by linarith only [h.lower,hl]) hA]
  have h₁ : 1 ≤ 1.03*l := by linarith only [h.lower,h.hz]
  have hap := mul_nonneg hA hl.le
  have hbp := mul_nonneg hb hap
  have hmp : M ≤ 1.03*B*M*l := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb hm),
      mul_le_mul_of_nonneg_right h.hb hm]
  have hu : U ≤ 1.025*A*l + 1/2^30*M := by linarith only [hz,hU,hap]
  have hd : min (17/2^39*W) (17/2^15*U) ≤
      min (18/2^39) (0.00054*A)*l + 1/2^40*M := by
    rw [← sub_le_iff_le_add,min_mul_of_nonneg _ _ hl.le]
    apply le_min
    · linarith only [min_le_left (17/2^39*W) (17/2^15*U),hw,hl,hm]
    · linarith only [min_le_right (17/2^39*W) (17/2^15*U),hu,hap,hm]
  have ho : |o-N| ≤ (0.00051+0.0000056*B)*A*l + 0.0000045*B*M*l +
      min (18/2^39) (0.00054*A)*l := by
    linarith only [ha.output,hd,hu,mul_le_mul_of_nonneg_left hu hb,hap,hbp,
      mul_le_mul_of_nonneg_left hM hb,mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb hm),
      mul_le_mul_of_nonneg_right h.hb hm,hm]
  have hn : |N-O*l| ≤ (0.000225+0.0000072*κ+0.0000014*B)*A*l + 0.000000001*B*M*l := by
    have he : |O*Z - O*l| ≤ A*((0.000108+0.0000035*κ+0.00000132*B)*Z) := by
      rw [← mul_sub,abs_mul,abs_sub_comm Z l]
      exact mul_le_mul hO h.discrepancy (abs_nonneg _) hA
    refine (abs_sub_le N (O*Z) (O*l)).trans ?_
    linarith only [hN,he,hz,mul_le_mul_of_nonneg_left hz h.hk,
      mul_le_mul_of_nonneg_left hz hb,hmp,hap,mul_nonneg h.hk hap,hbp,hm]
  rw [show o/l-O = (o-O*l)/l by field_simp,abs_div,abs_of_pos hl,div_le_iff₀ hl]
  refine (abs_sub_le o N (O*l)).trans ?_
  linarith only [ho,hn,hap,hbp,mul_nonneg (mul_nonneg hb hm) hl.le]

include hR hy

private theorem estimate :
    |y-O| ≤ (0.00075 + 0.0000075*(κ+B))*A + 0.0000046*B*M +
      min (18/2^39) (0.00054*A) := by
  have he := h.ratio ha hM hO hN hU
  have hA := (abs_nonneg _).trans hO
  have hl : 0 < l := by linarith only [h.range.1]
  have hm : 1/2^24 ≤ B*M := by
    have hm : 0 ≤ M := by linarith only [hM]
    linarith only [hM,mul_le_mul_of_nonneg_right h.hb hm]
  have hn : |o/l| ≤ 1.07*A + 0.00000451*B*M := by
    linarith only [he,abs_sub_abs_le_abs_sub (o/l) O,hO,hA,min_le_right (18/2^39) (0.00054*A),
      mul_le_mul_of_nonneg_right h.hu hA,mul_le_mul_of_nonneg_right h.hk' hA]
  have hr : |o*R-o/l| ≤ 3.1/2^24 * |o/l| := by
    rw [div_eq_mul_inv,← mul_sub,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hl)]
    linarith only [mul_le_mul_of_nonneg_left hR (abs_nonneg o)]
  have hmul : |y-o/l| ≤ 0.000001*A + 0.000000001*B*M := by
    refine (abs_sub_le y (o*R) (o/l)).trans ?_
    linarith only [hy,hr,abs_sub_abs_le_abs_sub (o*R) (o/l),hn,hm,hA]
  refine (abs_sub_le y (o/l) O).trans ?_
  linarith only [hmul,he,hm,hA,mul_nonneg h.hk hA,mul_le_mul_of_nonneg_right h.hb hA]

/-- This also rules out overflow at the conversion when A ≤ M ≤ 2¹⁵. -/
theorem before_half : |y| ≤ 1.08*A + 0.0000046*B*M := by
  have hA := (abs_nonneg _).trans hO
  linarith only [h.estimate ha hM hO hN hU hR hy,abs_sub_abs_le_abs_sub y O,hO,hA,
    min_le_right (18/2^39) (0.00054*A),mul_le_mul_of_nonneg_right h.hu hA,
    mul_le_mul_of_nonneg_right h.hk' hA]

/-- The two D15 estimates complement the two half conversion bounds.
For a relative rounding use the absolute allowance for D15. At the
half floor, D15 instead costs at most 0.00054 times the weighted mean. -/
theorem finishO {out : ℝ} (hout : |out-y| ≤ max (|y|/2^11) (1/2^25)) :
    |out-O| ≤ errorO B κ A M := by
  have hA := (abs_nonneg _).trans hO
  have hm : 0 ≤ M := by linarith only [hM]
  have hb : 0 ≤ B := by linarith only [h.hb]
  have hf : |out-y| + min (18/2^39) (0.00054*A) ≤ 0.00054*A + 0.000000003*B*M + 1/2^25 := by
    rw [← le_sub_iff_add_le]
    refine hout.trans (max_le ?_ ?_)
    · linarith only [h.before_half ha hM hO hN hU hR hy,hA,mul_nonneg hb hm,
        min_le_left (18/2^39) (0.00054*A)]
    · linarith only [min_le_right (18/2^39) (0.00054*A),mul_nonneg hb hm]
  refine (abs_sub_le out y O).trans ?_
  unfold errorO
  linarith only [hf,h.estimate ha hM hO hN hU hR hy,hA,mul_nonneg hb hm,
    mul_nonneg h.hk hA,mul_nonneg hb hA]

end

#print axioms range
#print axioms finishL
#print axioms before_half
#print axioms finishO

end Totals
end Lachesis.FA4.Out.Online
