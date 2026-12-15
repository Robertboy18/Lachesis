import Proofs.FA4.Output.Row.Weight
import Proofs.FA4.Output.Soft.Center
import Proofs.Kit.Value.Round.Approx
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Convert

/-!
# The threshold decision

The subtraction floor can be amplified by the entire range of a finite
scale. Even 2¹²⁸ times the floor costs only four single-precision units
of roundoff in the scaled distance. On a move the distance exceeds 7.9.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Float (f32)
open Online (Move)

variable {old peak c diff delta a : Nat}

set_option maxRecDepth 4096 in
private theorem threshold_lt (h : (f32.ex false delta).fin = true) :
    threshold.apply [delta,0xc1000000] = 0 ↔ val f32 delta < -8 := by
  have h₀ : val f32 0xc1000000 = -8 := by
    norm_num [val,Float.Ex.toRat,show f32.ex false 0xc1000000 = .num true (2^23) 1 (-20) from rfl]
  have h₁ := Float.f32_cmp h (y := 0xc1000000) rfl
  change _ = some (compare (val f32 delta) (val f32 0xc1000000)) at h₁
  rw [h₀] at h₁
  simp only [threshold,AluOp.apply,h₁]
  rw [← compare_lt_iff_lt]
  cases compare (val f32 delta) (-8) <;> decide

private theorem scale_sub {x y z t : ℝ}
    (hc : 0 ≤ x) (hc' : x ≤ 2^128) (h : y ≤ 0)
    (hd : |z-y| ≤ max (|y|/2^24) (1/2^150)) (ht : t = -(x*y)) :
    |x*z + t| ≤ (t+4)/2^24 := by
  have h₀ : x*|y| = t := by rw [abs_of_nonpos h,ht,mul_neg]
  rw [show x*z+t = x*(z-y) by rw [ht]; ring,abs_mul,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left hd hc).trans ?_
  rw [mul_max_of_nonneg _ _ hc,mul_div_assoc',h₀]
  have ht' : 0 ≤ t := by rw [← h₀]; positivity
  exact max_le (by linarith) (by linarith)

/-- The scaled difference used by the branch and the exponent for
the rescale. Covers close, equal and distant scores uniformly. -/
private theorem difference
    (hx : (f32.ex false c).pos = true)
    (ho : (f32.ex false old).fin = true ∧ |val f32 old| ≤ 8*2^36)
    (hp : (f32.ex false peak).fin = true ∧ |val f32 peak| ≤ 8*2^36)
    (hlt : val f32 old ≤ val f32 peak)
    (hl : |val f32 c * val f32 old| ≤ 2^10) (hu : |val f32 c * val f32 peak| ≤ 2^10)
    (hd : (single .sub).gives [old,peak] diff)
    (hm : (single .mul).gives [c,diff] delta) :
    let D := val f32 c * val f32 peak - val f32 c * val f32 old
    (f32.ex false delta).fin = true ∧ 0 ≤ D ∧ |val f32 delta + D| ≤ (2.01*D+4.01)/2^24 := by
  intro D
  obtain ⟨hf,hx'⟩ := Float.f32_pos hx
  have hx'' : val f32 c ≤ 2^128 := (le_abs_self _).trans (Float.f32_bound hf)
  have h₀ : 0 ≤ D := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hlt hx'.le)
  have h₁ : D ≤ 2^11 := by dsimp [D]; linarith [(abs_le.mp hl).1,(abs_le.mp hu).2]
  have hs : |val f32 old - val f32 peak| ≤ 2^120 :=
    (abs_sub _ _).trans (by linarith [ho.2,hp.2])
  obtain ⟨hf',hd'⟩ := Float.f32_sub hd ho.1 hp.1 hs
  have he : |val f32 c*val f32 diff + D| ≤ (D+4)/2^24 :=
    scale_sub hx'.le hx'' (sub_nonpos.mpr hlt) hd' (by unfold D val; ring)
  have hb : |val f32 c*val f32 diff| ≤ D + (D+4)/2^24 := by
    rw [abs_le] at he ⊢
    constructor <;> linarith
  obtain ⟨hf'',he',-⟩ := Float.f32_mul hm hf hf' (hb.trans (by linarith))
  have he'' : |val f32 delta - val f32 c*val f32 diff| ≤ (D+(D+4)/2^24)/2^24 + 1/2^150 := by
    exact he'.trans (max_le (by unfold val at hb; linarith) (by linarith))
  refine ⟨hf'',h₀,?_⟩
  rw [abs_le] at he he'' ⊢
  constructor <;> linarith


theorem select_move
    (hx : (f32.ex false c).pos = true)
    (ho : (f32.ex false old).fin = true ∧ |val f32 old| ≤ 8*2^36)
    (hp : (f32.ex false peak).fin = true ∧ |val f32 peak| ≤ 8*2^36)
    (hlt : val f32 old ≤ val f32 peak)
    (hl : |val f32 c * val f32 old| ≤ 2^10) (hu : |val f32 c * val f32 peak| ≤ 2^10)
    (hd : (single .sub).gives [old,peak] diff)
    (hm : (single .mul).gives [c,diff] delta) (he : Float.Holds .ex2 true [delta] a) :
    let m := select delta old peak
    let f := select delta 0x3f800000 a
    (f32.ex false f).fin = true ∧
      Move (val f32 c*val f32 m-val f32 c*val f32 old) (val f32 f) ∧
      val f32 c*val f32 peak-val f32 c*val f32 m ≤ 8.0001 := by
  obtain ⟨hf,h₀,h⟩ := difference hx ho hp hlt hl hu hd hm
  let q := threshold.apply [delta,0xc1000000]
  have hs (x y : Nat) : select delta x y = if q = 0 then y else x := rfl
  dsimp only
  rw [hs,hs]
  split
  next hq =>
    have lt := (threshold_lt hf).mp hq
    obtain ⟨hfa,hp',he'⟩ := he.ex2_error hf (show val f32 delta ≤ 9 by linarith)
    rw [abs_le] at h
    refine ⟨hfa,.inr ⟨by linarith,val f32 delta,?_,hp',he'⟩,by linarith⟩
    rw [abs_le]
    constructor <;> linarith
  next hq =>
    have ge := not_lt.mp (mt (threshold_lt hf).mpr hq)
    exact ⟨rfl,.inl ⟨sub_self _,Float.f32_one⟩,by linarith [(abs_le.mp h).2]⟩

#print axioms select_move

end Lachesis.FA4.Out.Softmax
