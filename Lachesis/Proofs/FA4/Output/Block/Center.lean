import Proofs.FA4.Output.Block.Threshold
import Proofs.FA4.Output.Maximum

/-! # From the selected peak to a common exponent bias -/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Float (f32)
open Lachesis.Front (KLaunch KDecoded)
open Online (Move)

variable {ℓ : KLaunch} {d : KDecoded} {c old m a n : Nat}
  {b : Matrix.Block ℓ c} {S : Nat → Nat} {κ : ℝ}

theorem Center.move
    (h : Center (b.z == 0) (arg ℓ 9 0 4) (score ℓ (b.z == 0) S) old m a n)
    (hv : TileInputs ℓ d)
    (hs : ∀ k < 128, S k < 2^32 ∧ (f32.ex false (S k)).fin = true ∧ |val f32 (S k)| ≤ 8*2^36)
    (hw : ∀ k < 128, 128*(keys ℓ-1-b.z)+k < seqK ℓ → |scale ℓ*val f32 (S k)| ≤ 2^10)
    (ho : b.z ≠ 0 → old < 2^32 ∧ (f32.ex false old).fin = true ∧
      |val f32 old| ≤ 8*2^36 ∧ |scale ℓ*val f32 old| ≤ 2^10) :
    let r := scale ℓ*val f32 m
    (f32.ex false a).fin = true ∧
      Move (r - (if b.z = 0 then r else scale ℓ*val f32 old)) (val f32 a) ∧
      ∀ k < 128, 128*(keys ℓ-1-b.z)+k < seqK ℓ → scale ℓ*val f32 (S k) - r ≤ 8.0001 := by
  obtain ⟨peak,_,_,hp,hc,_⟩ := h
  obtain ⟨src,hmax,hprev,hsan⟩ := hp.maximum hv.toTileShape
    (fun k hk => ⟨(hs k hk).1,(hs k hk).2.1⟩) (fun hz => ⟨(ho hz).1,(ho hz).2.1⟩)
  have hl (k) (hk : k < 128) (hj : 128*(keys ℓ-1-b.z)+k < seqK ℓ) :
      scale ℓ*val f32 (S k) ≤ scale ℓ*val f32 peak :=
    mul_le_mul_of_nonneg_left (hmax _ hk hj) (Float.f32_pos hv.scale).2.le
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
        |val f32 peak| ≤ 8*2^36 ∧ |scale ℓ*val f32 peak| ≤ 2^10 := by
      rcases src with ⟨-,rfl⟩ | ⟨k,hk,hj,rfl⟩
      · exact ⟨hf,hmag,hu⟩
      exact ⟨(hs k hk).2.1,(hs k hk).2.2,hw _ hk hj⟩
    obtain ⟨diff,delta,u,hd,hm,he,rfl,rfl,-⟩ := hc
    rw [ite_eq_right hz']
    obtain ⟨ha,hg,hgap⟩ := select_move hv.scale ⟨hf,hmag⟩ ⟨hpf,hpm⟩ (hprev hz') hu hps hd hm he
    refine ⟨ha,hg,fun k hk hj => ?_⟩
    unfold scale
    have hh := hl _ hk hj
    unfold scale at hh
    linarith only [hh,hgap]

theorem Center.bias
    (h : Center (b.z == 0) (arg ℓ 9 0 4) (score ℓ (b.z == 0) S) old m a n)
    (hv : TileInputs ℓ d)
    (hs : ∀ k < 128, S k < 2^32 ∧ (f32.ex false (S k)).fin = true)
    (ho : b.z ≠ 0 → old < 2^32 ∧ (f32.ex false old).fin = true)
    (hm : (f32.ex false m).fin = true)
    (hk : |scale ℓ*val f32 m| ≤ κ) (hu : κ ≤ 2^10) :
    n < 2^32 ∧ (f32.ex false n).fin = true ∧
      |val f32 n + scale ℓ*val f32 m| ≤ κ/2^24 + 1/2^150 := by
  obtain ⟨-,-,-,u,hx,hy⟩ := h.saved hv.toTileShape hs ho
  obtain ⟨hf,he,-⟩ := Float.f32_mul hx (Float.f32_pos hv.scale).1 hm
    (hk.trans (by linarith))
  have herr : |val f32 u-scale ℓ*val f32 m| ≤ κ/2^24 + 1/2^150 := by
    exact he.trans (max_le (by unfold scale val at hk; linarith)
      (by linarith [(abs_nonneg _).trans hk]))
  have h₀ : |val f32 u| ≤ 2^127 := by
    linarith [abs_sub_abs_le_abs_sub (val f32 u) (scale ℓ*val f32 m)]
  obtain ⟨hf',he'⟩ := Float.f32_sub_zero_left hy (AluOp.gives_f32_lt hx) hf h₀
  refine ⟨AluOp.gives_f32_lt hy,hf',?_⟩
  change val f32 n = -val f32 u at he'
  rw [he',neg_add_eq_sub,abs_sub_comm]
  exact herr

#print axioms Center.move
#print axioms Center.bias

end Lachesis.FA4.Out.Softmax
