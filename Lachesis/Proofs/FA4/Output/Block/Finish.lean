import Proofs.FA4.Output.Block.Advance
import Proofs.FA4.Output.Row

/-!
# Rounding the final row

Apply the row theorem at the last PV word. Its denominator range
justifies both approximate instructions. The preconversion estimate
controls the selected field independently of the other lane of its pair.
-/

namespace Lachesis.FA4.Out

open Lachesis.Float (f32 f16)
open Softmax (single)

namespace Normalize

open Lachesis.Float (f32_cmp f32_zero)

variable {sum : Nat}

def nonzero : AluOp := .fsetp ⟨true,false,true,false⟩ Float.f32 false 1

theorem test (hf : (f32.ex false sum).fin = true) (hu : 0 < val f32 sum) :
    nonzero.apply [sum,0] = 1 := by
  have hh : ((f32.ex false 0).toRat : ℝ) < ((f32.ex false sum).toRat : ℝ) := f32_zero.trans_lt hu
  rw [nonzero,AluOp.apply,f32_cmp hf rfl,compare_gt_iff_gt.mpr hh]
  rfl

theorem zero (hf : (f32.ex false sum).fin = true) (hu : val f32 sum = 0) :
    nonzero.apply [sum,0] = 0 := by
  unfold val at hu
  rw [nonzero,AluOp.apply,f32_cmp hf rfl,compare_eq_iff_eq.mpr (hu.trans f32_zero.symm)]
  rfl

end Normalize

private theorem log_constant :
    |val f32 0x3f317218| ≤ 1 ∧
    |val f32 0x3f317218-Real.log 2| ≤ 0.05/2^24 * Real.log 2 := by
  have he : val f32 0x3f317218 = 11629080 / 2^24 := by
    norm_num [val, Float.Ex.toRat,
      show f32.ex false 0x3f317218 = .num false 11629080 1 (-24) from rfl]
  have h := abs_le.mp Real.log_two_near_10
  rw [he]
  exact ⟨by norm_num,abs_le.mpr (by constructor <;> linarith only [h.1,h.2])⟩

private theorem log_round {m l g y z a : Nat}
    (ha : (f32.ex false a).fin = true) (hf : (f32.ex false m).fin = true)
    (hm : |val f32 a*val f32 m| ≤ 2^10) (hl : (f32.ex false l).fin = true)
    (hr : 1/2 ≤ val f32 l ∧ val f32 l ≤ 2^29)
    (hg : Float.Holds .lg2 true [l] g)
    (hy : (single .fma).gives [a,m,g] y)
    (hz : (single .mul).gives [y,0x3f317218] z) :
    let u := val f32 a*val f32 m+val f32 g
    let v := val f32 y*val f32 0x3f317218
    (f32.ex false z).fin = true ∧
      |val f32 g-Real.logb 2 (val f32 l)| ≤ 29*(5/2^24+4/2^48)+1/2^125 ∧
      |val f32 y-u| ≤ |u|/2^24+1/2^150 ∧
      |val f32 z-v| ≤ |v|/2^24+1/2^150 := by
  intro u v
  obtain ⟨hg',he⟩ := hg.lg2_error hl hr.1 hr.2
  change |val f32 g-Real.logb 2 (val f32 l)| ≤ _ at he
  have h₁ : |val f32 g| ≤ 30 := by
    linarith only [he,Float.logb_two_abs hr.1 hr.2,
      abs_sub_abs_le_abs_sub (val f32 g) (Real.logb 2 (val f32 l))]
  have hu : |u| ≤ 1054 := (abs_add_le _ _).trans (by linarith only [hm,h₁])
  obtain ⟨hf',h₂⟩ := Float.f32_fma hy ha hf hg' (hu.trans (by norm_num))
  have he' : |val f32 y-u| ≤ |u|/2^24+1/2^150 :=
    h₂.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have hv : |v| ≤ 2^120 := by
    unfold v
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) log_constant.1).trans ?_
    linarith only [hu,he',abs_sub_abs_le_abs_sub (val f32 y) u]
  obtain ⟨hz',h₃,-⟩ := Float.f32_mul hz hf' rfl hv
  exact ⟨hz',he,he',h₃.trans (max_le_add_of_nonneg (by positivity) (by positivity))⟩

private theorem divide_round {w l y r : Nat}
    (hw : (f32.ex false w).fin = true) (ho : |val f32 w| ≤ 2^45)
    (hl : (f32.ex false l).fin = true) (hu : 1/2 ≤ val f32 l ∧ val f32 l ≤ 2^29)
    (hr : Float.Holds .rcp true [l] r) (hy : (single .mul).gives [w,r] y) :
    let u := val f32 w*val f32 r
    (f32.ex false y).fin = true ∧
      |val f32 r-(val f32 l)⁻¹| ≤ 3.1/2^24*(val f32 l)⁻¹ ∧
      |val f32 y-u| ≤ |u|/2^24+1/2^150 := by
  intro u
  obtain ⟨hf,hp,he⟩ := hr.rcp_error hl hu.1 hu.2
  change 0 < val f32 r at hp
  change |val f32 r-(val f32 l)⁻¹| ≤ 3.1/2^24*(val f32 l)⁻¹ at he
  have hm : |val f32 r| ≤ 3 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hu.1
    rw [one_div (val f32 l)] at h
    rw [abs_of_pos hp]
    linarith only [h,(abs_le.mp he).2]
  have hi : |u| ≤ 2^120 := by
    unfold u
    rw [abs_mul]
    exact (mul_le_mul ho hm (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨hy',he',-⟩ := Float.f32_mul hy hw hf hi
  exact ⟨hy',he,he'.trans (max_le_add_of_nonneg (by positivity) (by positivity))⟩

/-- Normalize any nonempty stream at its last saved reference. The
reciprocal, log and both packed output choices are those of the run. -/
theorem Online.Boundary.finish {a : Online.Column} {m l w : Nat} {O A L : ℝ}
    (h : Online.Boundary a a.B 0 m l w) (hn : 0 < a.n)
    (hO : O = (∑ k ∈ Finset.range a.n, (2:ℝ)^(a.score k)*val a.fmt (a.V k)) /
      ∑ k ∈ Finset.range a.n, (2:ℝ)^(a.score k))
    (hA : A = (∑ k ∈ Finset.range a.n, (2:ℝ)^(a.score k)*|val a.fmt (a.V k)|) /
      ∑ k ∈ Finset.range a.n, (2:ℝ)^(a.score k))
    (hL : L = Real.log (∑ k ∈ Finset.range a.n, (2:ℝ)^(a.score k))) :
    (f32.ex false l).fin = true ∧ 0 < val f32 l ∧
    (∀ {g y z}, Float.Holds .lg2 true [l] g →
      (single .fma).gives [a.scale,m,g] y → (single .mul).gives [y,0x3f317218] z →
      (f32.ex false z).fin = true ∧
        |val f32 z-L| ≤ logError a.B a.κ + |L|/2^22) ∧
    ∀ {r hi lo z}, Float.Holds .rcp true [l] r →
      (single .mul).gives [w,r] (if a.e%2 = 0 then lo else hi) →
      (AluOp.fcvt (.flt f32) a.fmt 2 1 .rn false false false).gives [hi,lo] z →
      let v := bits z (16*(a.e%2)) 16
      (a.fmt.ex false v).fin = true ∧
      |val a.fmt v-O| ≤ a.precision.error a.B a.κ A a.M := by
  obtain ⟨ref,steps⟩ := h.active hn
  obtain ⟨hh,hlog,hout⟩ := row_bound steps a.cover a.count a.budget.1 a.budget.2
    a.magnitude.1 a.magnitude.2 a.bound ref.approx hO hA hL
  refine ⟨h.denominator,by linarith only [hh.1],?_,?_⟩
  · intro g y z hg hy hz
    obtain ⟨hfin,h₁,h₂,h₃⟩ := log_round (Float.f32_pos a.positive).1 ref.finite
      (ref.bound.trans a.budget.2) h.denominator hh hg hy hz
    exact ⟨hfin,hlog h₁ h₂ log_constant.2 h₃⟩
  · intro r hi lo z hr hy hc
    have ho := (steps.bounds a.count a.budget.1 a.budget.2 a.nonneg a.magnitude.2 a.bound).2.2
    obtain ⟨hy',h₁,h₂⟩ := divide_round h.numerator ho h.denominator hh hr hy
    obtain ⟨hb',h₃⟩ := hout h₁ h₂
    obtain ⟨hfin,h₄,-⟩ := a.rounding hc (by omega : a.e%2 < 2) hy' hb'
    refine ⟨hfin,h₃ h₄ fun hz => ?_⟩
    rcases a.format with ⟨hf,-⟩|⟨-,hM⟩
    · rw [hf] at hfin ⊢; exact Float.f16_gap hfin
    · linarith

#print axioms Online.Boundary.finish

end Lachesis.FA4.Out
