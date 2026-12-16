import Proofs.Kit.Value.Dot.Window
import Proofs.Kit.Value.Dot.Round

/-! # The window of a Blackwell dot product

For an active product the magnitude budget covers at least the
smallest normal f32. Without one, alignment reproduces C exactly,
including a subnormal. The raw place budget B can exceed that
magnitude budget, as a subnormal operand can set the window.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Fmt f16 f32 Term)

private theorem on_grid (s : ℤ) {q : ℤ} (h : -149 ≤ q) :
    ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ) := by
  refine ⟨s.natAbs * 2 ^ (q+149).toNat,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← zpow_natCast,
    Int.toNat_of_nonneg (by omega),← zpow_add₀ two_ne_zero,show q+149+-149=q by omega]

theorem product_align {c : Nat} {t : Term} {ps : List Term} {S B : ℝ}
    (ht : f32.decode c = some t)
    (hc : |((f32.ex false c).toRat : ℝ)| ≤ B)
    (le : S ≤ B)
    (hp : ∀ u ∈ ps, u.frac ≤ 25 ∧ (u.sig ≠ 0 → (2:ℝ) ^ (-126:ℤ) ≤ S ∧ (2:ℝ) ^ u.exp ≤ B)) :
    let (s,q) := fused 25 (-133) (t::ps)
    ((2:ℝ) ^ (-126:ℤ) ≤ S ∨ ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ)) ∧
    |(s : ℝ) * 2 ^ q - (((f32.ex false c).toRat : ℝ) +
      (ps.map (fun u => (u.sig : ℝ) * 2 ^ (u.exp - u.frac : ℤ))).sum)| ≤
      ps.length * B / 2^25 := by
  obtain ⟨hf,hl,hb⟩ := Fmt.decode_place ht
  change t.frac = 23 at hf
  change -126 ≤ t.exp at hl
  change (2:ℝ)^t.exp ≤ max |((f32.ex false c).toRat : ℝ)| (2 ^ (-126:ℤ)) at hb
  by_cases h : ∃ u ∈ ps, u.sig ≠ 0
  · obtain ⟨u,hu,hz⟩ := h
    have hS := ((hp u hu).2 hz).1
    have h₀ := hS.trans le
    have hh := fused_error (F:=25) (ts:=t::ps) (B:=B) (lo := -133)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · exact (hp v hv).1)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact fun _ => hb.trans (max_le hc h₀)
        · exact fun hn => ((hp v hv).2 hn).2)
      (le_trans (by norm_num) h₀) (by have := List.length_pos_of_mem hu; simp only [List.length_cons]; omega)
    generalize fused 25 (-133) (t::ps) = z at hh ⊢
    obtain ⟨s,q⟩ := z
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_sub_cancel_right,← Fmt.signed_decode ht] at hh
    exact ⟨.inl hS,hh⟩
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
      exact .inr (on_grid _ (by omega))
    · rw [he,Fmt.signed_decode ht,List.sum_eq_zero,add_zero,sub_self,abs_zero]
      · have := (abs_nonneg _).trans hc
        positivity
      · intro x hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        simp [hz u hu]

#print axioms product_align

end Lachesis.Numerics
