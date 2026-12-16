import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Convert
import Proofs.Kit.Value.Dot

/-!
# Rounding the two short-format operands

The same packed conversion occurs before the PV multiplication and
after normalization. Only the selected lane has to be in range. The
neighbour can even be an unspecified NaN. The absolute floor is half
the smallest subnormal of the destination format.
-/

namespace Lachesis.FA4.Out

open Lachesis.Float (Fmt f16 f32)

/-- One of the two fields of a round-to-nearest packed result. -/
def Converted (f : Fmt) (δ : Precision) : Prop :=
  ∀ {hi lo z i : Nat},
    (AluOp.fcvt (.flt f32) f 2 1 .rn false false false).gives [hi,lo] z →
    i < 2 →
    let x := if i = 0 then lo else hi
    let w := bits z (16*i) 16
    (f32.ex false x).fin = true → |val f32 x| ≤ 65504 →
    (f.ex false w).fin = true ∧
    |val f w - val f32 x| ≤ max (δ.unit*|val f32 x|) δ.absolute ∧
    (0 ≤ val f32 x → 0 ≤ val f w) ∧ (val f32 x = 0 → val f w = 0)

theorem half_converted : Converted f16 .half := by
  intro hi lo z i hc hi' x w hf hb
  obtain ⟨hf',he,hp,hz⟩ := Float.f16_convert hc hi' hf hb
  refine ⟨hf',?_,hp,hz⟩
  rw [show Precision.half.unit = 1/2^11 from rfl,one_div,inv_mul_eq_div]
  exact he

variable {P : Nat → Nat} {p j : Nat} {f : Fmt} {δ : Precision}

/-- The very word used by PV. Masked probabilities stay exactly zero. -/
theorem Converted.probability (h : Converted f δ)
    (hc : ∃ y, (AluOp.fcvt (.flt f32) f 2 1 .rn false false false).gives
      [P (2*(j/2)+1),P (2*(j/2))] y ∧ p = bits y (16*(j%2)) 16)
    (hf : (f32.ex false (P j)).fin = true)
    (hn : 0 ≤ val f32 (P j)) (hu : val f32 (P j) ≤ 257) :
    Numerics.Operand f p ∧ 0 ≤ val f p ∧
    |val f p-val f32 (P j)| ≤ δ.unit*val f32 (P j)+δ.absolute ∧
    (P j = 0 → val f p = 0) := by
  obtain ⟨y,hc,rfl⟩ := hc
  have e : (if j%2 = 0 then P (2*(j/2)) else P (2*(j/2)+1)) = P j := by
    split <;> congr 1 <;> omega
  have hb : |val f32 (P j)| ≤ 65504 := by rw [abs_of_nonneg hn]; linarith
  have hv := h hc (Nat.mod_lt j (by decide : 0 < 2))
  dsimp only at hv
  rw [e] at hv
  obtain ⟨hf',he,hp,hz⟩ := hv hf hb
  let u := bits y (16*(j%2)) 16
  rw [abs_of_nonneg hn] at he
  have hδ := (show (0:ℝ) ≤ 1/2^11 by norm_num).trans δ.lower
  have he' := he.trans (max_le_add_of_nonneg (mul_nonneg hδ hn) δ.nonneg)
  refine ⟨⟨hf',?_⟩,hp hn,he',fun h₀ => hz (by rw [h₀]; exact Float.f32_zero)⟩
  change |val f u| ≤ 2^16
  rw [abs_of_nonneg (hp hn)]
  linarith only [hu,δ.ceiling,mul_le_mul_of_nonneg_right δ.upper hn,(abs_le.mp he').2]

#print axioms half_converted
#print axioms Converted.probability

end Lachesis.FA4.Out
