import Proofs.Kit.Value.Dot.Window
import Proofs.Kit.Value.Dot.Round

/-! # The window of a Blackwell half dot product

A nonzero pair of halves has raw exponent at least −28, even when
both are subnormal. It therefore sets a grid no finer than 2⁻⁵³.
Without such a pair, alignment reproduces C exactly. In either case
the sum before rounding is a multiple of 2⁻¹⁴⁹, so gradual underflow
needs no absolute allowance.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Fmt f16 f32 Term)

private theorem on_grid (s : ℤ) {q : ℤ} (h : -149 ≤ q) :
    ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ) := by
  refine ⟨s.natAbs * 2 ^ (q+149).toNat,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← zpow_natCast,
    Int.toNat_of_nonneg (by omega),← zpow_add₀ two_ne_zero,show q+149+-149=q by omega]

theorem half_align {c : Nat} {t : Term} {ps : List Term} {B : ℝ}
    (ht : f32.decode c = some t)
    (hc : |((f32.ex false c).toRat : ℝ)| ≤ B)
    (hp : ∀ u ∈ ps, u.frac = 20 ∧ -28 ≤ u.exp ∧ (u.sig ≠ 0 → (2:ℝ) ^ u.exp ≤ B)) :
    let (s,q) := fused 25 (-133) (t::ps)
    (∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ)) ∧
    |(s : ℝ) * 2 ^ q - (((f32.ex false c).toRat : ℝ) +
      (ps.map (fun u => (u.sig : ℝ) * 2 ^ (u.exp - u.frac : ℤ))).sum)| ≤
      ps.length * B / 2^25 := by
  obtain ⟨hf,hl,hb⟩ := Fmt.decode_place ht
  change t.frac = 23 at hf
  change -126 ≤ t.exp at hl
  change (2:ℝ)^t.exp ≤ max |((f32.ex false c).toRat : ℝ)| (2 ^ (-126:ℤ)) at hb
  by_cases h : ∃ u ∈ ps, u.sig ≠ 0
  · obtain ⟨u,hu,hz⟩ := h
    have h₀ : (2:ℝ) ^ (-126:ℤ) ≤ B := by
      refine le_trans ?_ ((hp u hu).2.2 hz)
      exact zpow_le_zpow_right₀ (by norm_num) (le_trans (by decide : (-126:ℤ) ≤ -28) (hp u hu).2.1)
    have hh := fused_error (F:=25) (ts:=t::ps) (B:=B) (lo := -133)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · rw [(hp v hv).1]; decide)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact fun _ => hb.trans (max_le hc h₀)
        · exact (hp v hv).2.2)
      (by decide : (-133:ℤ) < -28) ⟨u,List.mem_cons_of_mem _ hu,hz,(hp u hu).2.1⟩
    generalize fused 25 (-133) (t::ps) = z at hh ⊢
    obtain ⟨s,q⟩ := z
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_sub_cancel_right,← Fmt.signed_decode ht] at hh
    exact ⟨on_grid s (by have := hh.1; omega),hh.2⟩
  · have hz : ∀ u ∈ ps, u.sig = 0 := by
      intro u hu
      exact by_contra fun hn => h ⟨u,hu,hn⟩
    have he := fused_zero (F:=25) (lo := -133) (t:=t) (by omega) (by omega) hz
    generalize fused 25 (-133) (t::ps) = z at he ⊢
    obtain ⟨s,q⟩ := z
    change (s:ℝ) * 2 ^ q = _ at he
    constructor
    · have hmag : (s.natAbs:ℝ) * 2 ^ q = t.sig.natAbs * (2:ℝ) ^ (t.exp - t.frac : ℤ) := by
        simpa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ q),
          abs_of_pos (by positivity : (0:ℝ) < 2 ^ (t.exp - t.frac : ℤ))] using congrArg abs he
      rw [hmag]
      exact on_grid _ (by omega)
    · rw [he,Fmt.signed_decode ht,List.sum_eq_zero,add_zero,sub_self,abs_zero]
      · have := (abs_nonneg _).trans hc
        positivity
      · intro x hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        simp [hz u hu]

#print axioms half_align

end Lachesis.Numerics
