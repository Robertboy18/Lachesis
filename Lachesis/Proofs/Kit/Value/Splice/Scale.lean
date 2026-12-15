import Proofs.Kit.Value.Splice.Fields

/-!
# Scaling by an exponent-field addition

A positive single-precision significand in [1,2) is scaled exactly by
adding a signed exponent to its exponent field. At exponent −127 the
implicit leading bit disappears. That case has an absolute error of at
most 2⁻¹²⁷ and maps one to zero.
-/

namespace Lachesis.Float

/-- The 32-bit wrapping operation sees only the low nine bits of the
exponent source. It accepts the two's-complement encoding as well. -/
theorem f32_splice {w t : Nat} {n : ℤ}
    (hw : w < 2^32) (hf : (f32.ex false w).fin = true)
    (hlo : 1 - 1 / 2^24 < ((f32.ex false w).toRat : ℝ))
    (hhi : ((f32.ex false w).toRat : ℝ) < 2)
    (ht : (t:ℤ) % 512 = n % 512) (hl : -127 ≤ n) (hu : n ≤ 127) :
    let v := (t*2^23 + w) % 2^32
    (f32.ex false v).fin = true ∧ 0 ≤ ((f32.ex false v).toRat : ℝ) ∧
    |((f32.ex false v).toRat : ℝ) - ((f32.ex false w).toRat : ℝ) * 2^n| ≤ 1/2^127 := by
  intro v
  obtain ⟨r,hr,hb,he,h⟩ := f32_unit hw hf hlo hhi
  have hv : v = ((n+126)*2^23 + r).toNat := by unfold v; omega
  rw [h]
  by_cases hn : n = -127
  · subst n
    have hm : r - 2^23 < 2^24 := by omega
    obtain ⟨hf',hy⟩ := f32_signed_place false (L := -126) le_rfl (by decide) hm (by omega)
    have ev : v = f32.sign false + (((-126:ℤ)+126)*2^23 + (r-2^23:Nat)).toNat := by
      rw [show f32.sign false = 0 from rfl]; omega
    rw [ev,hy]
    refine ⟨hf',by simp only [Bool.false_eq_true,↓reduceIte,one_mul]; positivity,?_⟩
    have hr' : (2:ℝ)^23 ≤ r := by exact_mod_cast hr
    have hb' : (r:ℝ) < 2^24 := by exact_mod_cast hb
    rw [Nat.cast_sub hr]
    norm_num
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨hf',hy⟩ := f32_signed_place false (L := n) (by omega) hu hb (fun _ => hr)
    have ev : v = f32.sign false + ((n+126)*2^23 + r).toNat := by
      rw [show f32.sign false = 0 from rfl]; omega
    rw [ev,hy]
    refine ⟨hf',by simp only [Bool.false_eq_true,↓reduceIte,one_mul]; positivity,?_⟩
    rw [zpow_sub₀ two_ne_zero]
    simp only [Bool.false_eq_true,↓reduceIte,one_mul]
    rw [show (2:ℝ)^(23:ℤ) = 2^23 by norm_num,show (r:ℝ)*(2^n/2^23) = r/2^23 * 2^n by ring]
    simp

#print axioms f32_splice

end Lachesis.Float
