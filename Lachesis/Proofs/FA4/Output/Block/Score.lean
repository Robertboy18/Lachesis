import Proofs.FA4.Output.Invariant
import Proofs.FA4.Output.ScoreError
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Convert

/-! # Transferring the row budget to the actual block and saved reference -/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Lachesis.FA4.Matrix (Block)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile e w k row : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ M : ℝ}

theorem TileShape.counts (hv : TileShape ℓ d) :
    1 ≤ FA4.keys ℓ ∧ FA4.keys ℓ ≤ 8192 ∧ seqK ℓ ≤ 128*FA4.keys ℓ := by
  have h := hv.keyCount
  have ht := hv.keys
  unfold seqK at ht ⊢
  unfold keyBlocks toInt at h
  split at h <;> omega

/-- A valid bound on a column may be replaced by a no larger one
satisfying the two range constraints used in the numerical proof. -/
theorem TileInputs.column (hv : TileInputs ℓ d)
    (hm : ∀ j < seqK ℓ, |inV ℓ d j e (head ℓ tile) (batch ℓ tile)| ≤ M) :
    ∃ m : ℝ, m ≤ M ∧ (m = 0 ∨ 1/2^24 ≤ m) ∧ m ≤ 2^15 ∧
      ∀ j < seqK ℓ, |inV ℓ d j e (head ℓ tile) (batch ℓ tile)| ≤ m := by
  rcases le_or_gt (1/2^24) M with h|h
  · exact ⟨min M (2^15),min_le_left _ _,.inr (le_min h (by norm_num)),min_le_right _ _,
      fun j hj => le_min (hm j hj) (hv.magnitude _)⟩
  refine ⟨0,(abs_nonneg _).trans (hm 0 hv.keys.1),.inl rfl,by norm_num,fun j hj => ?_⟩
  rcases Float.f16_gap (hv.finite 7 (by simp) [e,j,head ℓ tile,batch ℓ tile]) with hz|hz
  · unfold inV val; rw [hz,abs_zero]
  exact (h.not_ge (hz.trans (hm j hj))).elim

theorem TileInputs.budget (hv : TileInputs ℓ d)
    (hκ : ∀ j < seqK ℓ, Out.scale ℓ * size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ) : 0 ≤ κ :=
  le_trans (mul_nonneg (Float.f32_pos hv.scale).2.le
    ((abs_nonneg _).trans (abs_score _ _ _ _ _ _))) (hκ 0 hv.keys.1)

theorem Values.scaled_score (hv : Values ℓ d)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + row = i)
    (hκ : ∀ j < seqK ℓ, Out.scale ℓ * size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hw : scoreBits d b row k 8 = some w) (hj : 128*(FA4.keys ℓ-1-b.z)+k < seqK ℓ) :
    |Out.scale ℓ * val f32 w| ≤ κ ∧
      |Out.scale ℓ * val f32 w - Out.scale ℓ * score ℓ d i (128*(FA4.keys ℓ-1-b.z)+k)
        (head ℓ tile) (batch ℓ tile)| ≤ 80/2^24*κ := by
  obtain ⟨h₀,h₁⟩ := hv.score_error hw
  rw [ht,hi] at h₀ h₁
  have hc : 0 ≤ Out.scale ℓ := (Float.f32_pos hv.scale).2.le
  rw [abs_mul,abs_of_nonneg hc,← mul_sub,abs_mul,abs_of_nonneg hc]
  refine ⟨(mul_le_mul_of_nonneg_left h₀ hc).trans (hκ _ hj),?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ hc,hκ _ hj]

theorem Invariant.reference (h : Invariant b f G x s) (H : History d f G)
    (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (hκ : ∀ j < seqK ℓ, Out.scale ℓ * size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ) :
    s.m < 2^32 ∧ (f32.ex false s.m).fin = true ∧ |val f32 s.m| ≤ 8*2^36 ∧
    |Out.scale ℓ * val f32 s.m| ≤ κ ∧
    ∃ j < seqK ℓ, |Out.scale ℓ * val f32 s.m -
      Out.scale ℓ * score ℓ d i j (head ℓ tile) (batch ℓ tile)| ≤ 80/2^24*κ := by
  obtain ⟨⟨hw,hf⟩,a,ha,hg,-,k,-,hj,hd⟩ := h.maximum H hv hp
  obtain ⟨v,hv',-,hu⟩ := hv.score_finite a (t.2.val%128) k (le_refl 8)
  rw [Option.some.inj (hv'.symm.trans hd),Nat.cast_ofNat] at hu
  obtain ⟨hr,he⟩ := hv.scaled_score (by rw [ha,ht]) (by rw [hg,hi]) hκ hd hj
  exact ⟨hw,hf,hu,hr,_,hj,he⟩

#print axioms TileInputs.column
#print axioms Invariant.reference

end Lachesis.FA4.Out
