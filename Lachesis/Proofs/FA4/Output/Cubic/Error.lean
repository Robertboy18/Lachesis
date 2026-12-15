import Proofs.FA4.Output.Cubic.Reduction
import Proofs.FA4.Output.Cubic.Horner
import Proofs.Kit.Value.Splice.Scale

/-!
# Error of FA4's emulated exponential

The relative Horner estimate scales by the same power of two as the
reference. Clipping below −127 and the subnormal splice each consume
at most 2⁻¹²⁷ in absolute error before accounting for their product
with the relative term. This proof is per lane of `Expand`.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Float (f32 f32_splice)

private theorem shifted_eq (r y : Nat) :
    Graph.shifted AluOp.apply id id r y = (r*2^23 + y)%2^32 := by
  change ((r <<< (23:Nat))%2^32 + y)%2^32 = _
  rw [Nat.shiftLeft_eq,Nat.mod_add_mod]

private theorem scaled {x y p z : ℝ} {n : ℤ}
    (hr : x + n = max z (-127))
    (hp : |p - y * 2^n| ≤ 1/2^127)
    (hy : |y - 2^x| ≤ 0.000089 * 2^x) :
    |p - 2^z| ≤ 0.000089 * 2^z + 1/2^125 := by
  have hclip : |2^(x + (n:ℝ)) - (2:ℝ)^z| ≤ 1/2^127 := by
    rw [hr]
    rcases le_total (-127) z with h|h
    · rw [max_eq_left h,sub_self,abs_zero]; norm_num
    · rw [max_eq_right h,abs_of_nonneg (sub_nonneg.mpr
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) h))]
      have he : (2:ℝ)^(-127:ℝ) = 1/2^127 := by rw [Real.rpow_neg (by norm_num)]; norm_num
      rw [he]
      exact sub_le_self _ (by positivity)
  rw [Real.rpow_add (by norm_num),Real.rpow_intCast] at hclip
  rw [abs_le] at hy hp hclip ⊢
  obtain ⟨hlo,hhi⟩ := hy
  have hn : (0:ℝ) ≤ 2^n := by positivity
  constructor <;> linarith [mul_le_mul_of_nonneg_right hlo hn,mul_le_mul_of_nonneg_right hhi hn]

/-- The result of either emulated lane for a finite input. The error
bound also covers the clamp and the entire underflow tail. -/
theorem Expand.error {u p₀ p₁ i : Nat} (h : Expand u p₀ p₁) (hi : i < 2)
    (hf : (f32.ex false (element u i)).fin = true) (hx : val f32 (element u i) ≤ 9) :
    let p := if i = 0 then p₀ else p₁
    (f32.ex false p).fin = true ∧ 0 ≤ val f32 p ∧
      |val f32 p - (2:ℝ)^val f32 (element u i)| ≤
        0.000089 * (2:ℝ)^val f32 (element u i) + 1/2^125 := by
  obtain ⟨l,r,e,f,a,b,y,hl,hr,he,hf',ha,hb,hy,hw⟩ := h.lane hi
  obtain ⟨hl',hv⟩ := clip_value (element_lt _ _) hf hl
  obtain ⟨n,hn,hn',ht,hfin,x,hlo,hhi,hx',he'⟩ := Cubic.reduction hl'
    (by rw [hv]; exact le_max_right _ _) (by rw [hv]; exact max_le hx (by norm_num)) hr he hf'
  obtain ⟨hy',hlow,hhigh,hbound⟩ := Cubic.horner hlo hhi.le (AluOp.gives_f32_lt hf') hfin he' ha hb hy
  obtain ⟨hp,hnn,hs⟩ := f32_splice (AluOp.gives_f32_lt hy) hy' hlow hhigh ht hn (by omega)
  dsimp only
  rw [hw,shifted_eq]
  exact ⟨hp,hnn,scaled (hx'.trans hv) hs hbound⟩

#print axioms Expand.error

end Lachesis.FA4.Out.Softmax
