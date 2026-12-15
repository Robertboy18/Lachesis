import Proofs.FA4.Output.Cubic.Lane
import Proofs.Kit.Value.Round.Arithmetic

/-!
# Recovering the exponent and fraction

The directed addition at K:2433 rounds on the unit grid. Removing the
bias from that integer is exact. Only the final subtraction contributes
to the fraction error. The integer's low nine bits are also the ones
used by the wrapping shift.
-/

namespace Lachesis.FA4.Out.Cubic

open Softmax (single)
open Lachesis.Float (f32 f32_add_rm_floor f32_sub f32_sub_int_exact)

set_option maxRecDepth 4096 in
theorem reduction {l r e f : Nat}
    (hl : (f32.ex false l).fin = true) (hl₀ : -127 ≤ val f32 l) (hl₁ : val f32 l ≤ 9)
    (hr : (AluOp.flt .add f32 1 .rm false false).gives [l,0x4b400000] r)
    (he : (single .sub).gives [r,0x4b400000] e) (hf : (single .sub).gives [l,e] f) :
    ∃ n : ℤ, -127 ≤ n ∧ n ≤ 9 ∧ (r:ℤ) % 512 = n % 512 ∧
      (f32.ex false f).fin = true ∧
      ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ x + n = val f32 l ∧
        |val f32 f - x| ≤ max (x/2^24) (1/2^150) := by
  have hc : val f32 0x4b400000 = 12582912 := by
    norm_num [val,Float.Ex.toRat,show f32.ex false 0x4b400000 = .num false 12582912 1 0 from rfl]
  let z := val f32 l + val f32 0x4b400000
  have h₀ : 2^23 ≤ z := by unfold z; linarith
  have h₁ : z < 2^24 := by unfold z; linarith
  obtain ⟨hw,hr',hv⟩ := f32_add_rm_floor hr hl rfl h₀ h₁
  let n : ℤ := ⌊z⌋₊ - (12582912:ℤ)
  have hlow := Nat.floor_le (by linarith : 0 ≤ z)
  have hhigh := Nat.lt_floor_add_one z
  have hz : z = val f32 l + 12582912 := by unfold z; rw [hc]
  have hx : 0 ≤ val f32 l - n ∧ val f32 l - n < 1 := by
    unfold n; push_cast; constructor <;> linarith
  have hl' : (-128:ℤ) < n := by exact_mod_cast (show (-128:ℝ) < n by linarith [hx.2])
  have hu' : n ≤ 9 := by exact_mod_cast (show (n:ℝ) ≤ 9 by linarith [hx.1])
  have hn : val f32 r - val f32 0x4b400000 = n := by
    change val f32 r = ⌊z⌋₊ at hv
    rw [hv,hc]; unfold n; push_cast; rfl
  obtain ⟨he',hv'⟩ := f32_sub_int_exact he hr' rfl hn (by rw [abs_le]; omega)
  change val f32 e = n at hv'
  obtain ⟨hf',hb⟩ := f32_sub hf hl he'
    (by change |val f32 l - val f32 e| ≤ _; rw [hv',abs_of_nonneg hx.1]; linarith [hx.2])
  refine ⟨n,by omega,hu',?_,hf',_,hx.1,hx.2,sub_add_cancel _ _,?_⟩
  · change r = 149*2^23 + ⌊z⌋₊ at hw
    unfold n; omega
  · change |val f32 f - (val f32 l - val f32 e)| ≤ max (|val f32 l - val f32 e|/2^24) _ at hb
    rw [hv',abs_of_nonneg hx.1] at hb
    exact hb

#print axioms reduction

end Lachesis.FA4.Out.Cubic
