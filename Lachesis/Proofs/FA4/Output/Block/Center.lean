import Proofs.FA4.Output.Block.Threshold
import Proofs.FA4.Output.Maximum

/-! # From the selected peak to a common exponent bias -/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Float (f32)
open Lachesis.Front (KLaunch KDecoded)
open Online (Move)

variable {z start len c old m a n : Nat} {X S : Nat → Nat} {κ : ℝ}

theorem Center.move
    (h : Center (z == 0) c X old m a n)
    (mask : Mask len start S X) (act : start < len) (pos : (f32.ex false c).pos = true)
    (hs : ∀ k < 128, S k < 2^32 ∧ (f32.ex false (S k)).fin = true ∧ |val f32 (S k)| ≤ 8*2^36)
    (hw : ∀ k < 128, start+k < len → |val f32 c*val f32 (S k)| ≤ 2^10)
    (ho : z ≠ 0 → old < 2^32 ∧ (f32.ex false old).fin = true ∧
      |val f32 old| ≤ 8*2^36 ∧ |val f32 c*val f32 old| ≤ 2^10) :
    let r := val f32 c*val f32 m
    (f32.ex false a).fin = true ∧
      Move (r - (if z = 0 then r else val f32 c*val f32 old)) (val f32 a) ∧
      ∀ k < 128, start+k < len → val f32 c*val f32 (S k) - r ≤ 8.0001 := by
  obtain ⟨peak,_,_,hp,hc,_⟩ := h
  obtain ⟨src,hmax,hprev,hsan⟩ := hp.maximum mask act
    (fun k hk => ⟨(hs k hk).1,(hs k hk).2.1⟩) (fun hz => ⟨(ho hz).1,.inl (ho hz).2.1⟩)
  have hl (k) (hk : k < 128) (hj : start+k < len) :
      val f32 c*val f32 (S k) ≤ val f32 c*val f32 peak :=
    mul_le_mul_of_nonneg_left (hmax _ hk hj) (Float.f32_pos pos).2.le
  dsimp only
  rw [hsan] at hc
  split at hc
  next hz =>
    obtain ⟨-,rfl,rfl,-⟩ := hc
    rw [ite_eq_left (beq_iff_eq.mp hz)]
    exact ⟨rfl,.inl ⟨sub_self _,Float.f32_one⟩,fun k hk hj => by linarith [hl k hk hj]⟩
  next hz =>
    have hz' := mt beq_iff_eq.mpr hz
    obtain ⟨-,hf,hmag,hu⟩ := ho hz'
    obtain ⟨hpf,hpm,hps⟩ : (f32.ex false peak).fin = true ∧
        |val f32 peak| ≤ 8*2^36 ∧ |val f32 c*val f32 peak| ≤ 2^10 := by
      rcases src with ⟨-,rfl⟩ | ⟨k,hk,hj,rfl⟩
      · exact ⟨hf,hmag,hu⟩
      exact ⟨(hs k hk).2.1,(hs k hk).2.2,hw _ hk hj⟩
    obtain ⟨diff,delta,u,hd,hm,he,rfl,rfl,-⟩ := hc
    rw [ite_eq_right hz']
    obtain ⟨ha,hg,hgap⟩ := select_move pos ⟨hf,hmag⟩ ⟨hpf,hpm⟩ (hprev hz' hf) hu hps hd hm he
    refine ⟨ha,hg,fun k hk hj => ?_⟩
    have hh := hl _ hk hj
    linarith only [hh,hgap]

theorem bias_error {u : Nat} (pos : (f32.ex false c).pos = true)
    (hx : (single .mul).gives [c,m] u) (hy : (single .sub).gives [0,u] n)
    (hm : (f32.ex false m).fin = true)
    (hk : |val f32 c*val f32 m| ≤ κ) (hu : κ ≤ 2^10) :
    n < 2^32 ∧ (f32.ex false n).fin = true ∧
      |val f32 n + val f32 c*val f32 m| ≤ κ/2^24 + 1/2^150 := by
  obtain ⟨hf,he,-⟩ := Float.f32_mul hx (Float.f32_pos pos).1 hm
    (hk.trans (by linarith))
  have herr : |val f32 u-val f32 c*val f32 m| ≤ κ/2^24 + 1/2^150 := by
    exact he.trans (max_le (by unfold val at hk; linarith)
      (by linarith [(abs_nonneg _).trans hk]))
  have h₀ : |val f32 u| ≤ 2^127 := by
    linarith [abs_sub_abs_le_abs_sub (val f32 u) (val f32 c*val f32 m)]
  obtain ⟨hf',he'⟩ := Float.f32_sub_zero_left hy (AluOp.gives_f32_lt hx) hf h₀
  refine ⟨AluOp.gives_f32_lt hy,hf',?_⟩
  change val f32 n = -val f32 u at he'
  rw [he',neg_add_eq_sub,abs_sub_comm]
  exact herr

#print axioms Center.move
#print axioms bias_error

end Lachesis.FA4.Out.Softmax
