import Proofs.FA4.Output.Block.Center
import Proofs.FA4.Output.Cubic.Error

/-!
# Error at an active column, exact zero at a masked one

The argument rounding is charged uniformly over the entire score range.
Both exponential paths use the same relative and absolute envelope.
Neither projection assumes anything about the neighbouring lane's value.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Float (f32 f16)
open Lachesis.Front (KLaunch KDecoded)

variable {c n u i k x m p q : Nat} {S : Nat → Nat} {κ s r : ℝ}

private theorem centered_error {a b y : ℝ} (hk : 0 ≤ κ) (hu : κ ≤ 2^10)
    (ha : |a| ≤ κ) (hr : |r| ≤ κ) (hs : |a-s| ≤ 80/2^24*κ)
    (hg : a-r ≤ 8.0001) (hb : |b+r| ≤ κ/2^24+1/2^150)
    (hy : |y-(a+b)| ≤ max (|a+b|/2^24) (1/2^150)) :
    y ≤ 8.001 ∧ |y-(s-r)| ≤ (83*κ+1)/2^24 := by
  have hv : |a+b| ≤ 2*κ+κ/2^24+1/2^150 := by
    rw [abs_le] at ha hb hr ⊢
    constructor <;> linarith
  have he : |y-(a+b)| ≤ (2*κ+0.001)/2^24 :=
    hy.trans (max_le (by linarith) (by linarith))
  rw [abs_le] at he hb hs
  rw [abs_le]
  exact ⟨by linarith,by constructor <;> linarith⟩

theorem Pair.lane (h : Pair c S n k p q) (hi : i < 2) (hc : c < 2^32) (hn : n < 2^32)
    (hw : ∀ j < 128, S j < 2^32) (hk : k < 64) :
    let v := if i = 0 then p else q
    ∃ x, (single .fma).gives [S (2*k+i),c,n] x ∧ (x = 0xff800000 → v = 0) ∧
      ((f32.ex false x).fin = true → val f32 x ≤ 9 →
      (f32.ex false v).fin = true ∧ 0 ≤ val f32 v ∧
      |val f32 v - (2:ℝ)^val f32 x| ≤ 0.000089 * (2:ℝ)^val f32 x + 1/2^125) := by
  intro v
  obtain ⟨u,hf,ha⟩ := h
  refine ⟨element u i,?_,?_⟩
  · have h₀ : element (cat 32 (S (2*k+1)) (S (2*k))) i = S (2*k+i) := by
      rw [element,bits_cat hi (hw _ (by omega)) (hw _ (by omega))]
      split <;> congr 1 <;> omega
    have h₁ := Float.packed_lane hf hi
    simp only [List.map_cons,List.map_nil] at h₁
    change (single .fma).gives [element (cat 32 _ _) i,element (dup c) i,element (dup n) i]
      (element u i) at h₁
    rwa [h₀,element_dup hi hc,element_dup hi hn] at h₁
  split at ha
  · exact ⟨ha.masked hi,ha.error hi⟩
  have hm : Float.Holds .ex2 true [element u i] v := by
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact ha.1
    · exact ha.2
  refine ⟨fun h => hm.ex2_masked (by rw [h]; rfl),?_⟩
  intro hf hx
  obtain ⟨hv,hp,he⟩ := hm.ex2_error hf hx
  exact ⟨hv,hp,he.trans (by unfold val; gcongr; norm_num)⟩

private theorem exponent (hf : (single .fma).gives [m,c,n] x)
    (hm : (f32.ex false m).fin = true) (hc : (f32.ex false c).pos = true)
    (hn : (f32.ex false n).fin = true) (hk : 0 ≤ κ) (hu : κ ≤ 2^10)
    (ha : |val f32 c*val f32 m| ≤ κ) (hr : |r| ≤ κ)
    (hs : |val f32 c*val f32 m-s| ≤ 80/2^24*κ)
    (hg : val f32 c*val f32 m-r ≤ 8.0001) (hb : |val f32 n+r| ≤ κ/2^24+1/2^150) :
    (f32.ex false x).fin = true ∧ val f32 x ≤ 8.001 ∧
    |val f32 x-(s-r)| ≤ (83*κ+1)/2^24 := by
  have h₀ : |val f32 m*val f32 c+val f32 n| ≤ 2^120 := by
    rw [mul_comm]
    rw [abs_le] at ha hb hr ⊢
    constructor <;> linarith
  obtain ⟨hx,he⟩ := Float.f32_fma hf hm (Float.f32_pos hc).1 hn h₀
  rw [mul_comm] at he
  exact ⟨hx,centered_error hk hu ha hr hs hg hb he⟩


variable {ℓ : KLaunch} {d : KDecoded} {b : Matrix.Block ℓ c} {P : Nat → Nat}

theorem probability (hv : TileInputs ℓ d)
    (h : ∀ k < 64, Pair (arg ℓ 9 0 4) (score ℓ (b.z == 0) S) n k (P (2*k)) (P (2*k+1)))
    (hw : ∀ j < 128, S j < 2^32 ∧ (f32.ex false (S j)).fin = true)
    (hn : n < 2^32 ∧ (f32.ex false n).fin = true ∧ |val f32 n+r| ≤ κ/2^24+1/2^150)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hr : |r| ≤ κ) {j : Nat} (hj : j < 128)
    (hs : 128*(keys ℓ-1-b.z)+j < seqK ℓ → |scale ℓ*val f32 (S j)| ≤ κ ∧
      |scale ℓ*val f32 (S j)-s| ≤ 80/2^24*κ ∧ scale ℓ*val f32 (S j)-r ≤ 8.0001) :
    (f32.ex false (P j)).fin = true ∧ 0 ≤ val f32 (P j) ∧ val f32 (P j) ≤ 257 ∧
    (if 128*(keys ℓ-1-b.z)+j < seqK ℓ then
      ∃ x : ℝ, x ≤ 8.001 ∧ |x-(s-r)| ≤ (83*κ+1)/2^24 ∧
        |val f32 (P j)-(2:ℝ)^x| ≤ 0.000089*(2:ℝ)^x + 1/2^125
     else P j = 0) := by
  have hw' (i) (hi : i < 128) : score ℓ (b.z == 0) S i < 2^32 := by
    rw [masked_score hv.toTileShape b S hi]
    split
    · exact (hw _ hi).1
    · norm_num
  have hc : arg ℓ 9 0 4 < 2^32 := Nat.mod_lt _ (by decide : 0 < 256^4)
  have hl := (h (j/2) (by omega)).lane (Nat.mod_lt j (by decide : 0 < 2)) hc hn.1 hw' (by omega)
  dsimp only at hl
  rw [show (if j%2 = 0 then P (2*(j/2)) else P (2*(j/2)+1)) = P j by split <;> congr 1 <;> omega,
    Nat.div_add_mod,masked_score hv.toTileShape b S hj] at hl
  obtain ⟨x,hx,hm,he⟩ := hl
  split
  next ht =>
    rw [ite_eq_left ht] at hx
    obtain ⟨ha,hs,hg⟩ := hs ht
    obtain ⟨hf,hu',herr⟩ := exponent hx (hw _ hj).2 hv.scale hn.2.1 hk hu ha hr hs hg hn.2.2
    obtain ⟨hp,hp',hb⟩ := he hf (by linarith)
    exact ⟨hp,hp',Online.p_le hu' hb,_,hu',herr,hb⟩
  next ht =>
    rw [ite_eq_right ht] at hx
    rw [hm (Float.f32_fma_masked hx hv.scale hn.2.1)]
    exact ⟨rfl,Float.f32_zero.ge,Float.f32_zero.le.trans (by norm_num),rfl⟩

/-- Project the actual half operand. If masked, its exact zero
prevents the tail values of V from influencing the result. -/
theorem half_probability {j : Nat}
    (hc : ∃ y, convert.gives [P (2*(j/2)+1),P (2*(j/2))] y ∧ p = y / 2^(16*(j%2)) % 2^16)
    (hf : (f32.ex false (P j)).fin = true)
    (hn : 0 ≤ val f32 (P j)) (hu : val f32 (P j) ≤ 257) :
    (f16.ex false p).fin = true ∧ 0 ≤ val f16 p ∧
    |val f16 p-val f32 (P j)| ≤ val f32 (P j)/2^11+1/2^25 ∧
    (P j = 0 → val f16 p = 0) := by
  obtain ⟨y,hc,rfl⟩ := hc
  have e : (if j%2 = 0 then P (2*(j/2)) else P (2*(j/2)+1)) = P j := by
    split <;> congr 1 <;> omega
  have hb : |val f32 (P j)| ≤ 65504 := by rw [abs_of_nonneg hn]; linarith
  have h := Float.f16_convert hc (Nat.mod_lt j (by decide : 0 < 2))
    (by rw [e]; exact hf) (by rw [e]; exact hb)
  dsimp only at h
  rw [e] at h
  obtain ⟨hf',he,hp,hz⟩ := h
  refine ⟨hf',hp hn,?_,fun he => hz (by rw [he]; exact Float.f32_zero)⟩
  unfold val at hn ⊢
  rw [abs_of_nonneg hn] at he
  exact he.trans (max_le (by linarith) (by linarith))

#print axioms probability
#print axioms half_probability

end Lachesis.FA4.Out.Softmax
