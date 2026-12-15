import Proofs.FA4.Matrix.Sequence

/-!
# Completion waits and fences at the accesses they protect
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c j : Nat} {b : Block ℓ c} {i e : E} {m : Marker} {op : LaneOp}

theorem Soft.mark (ht : Soft b t) (H : Trace d f) (lo hi : Nat)
    (hl : 1177 ≤ lo ∧ lo < 2531) (hh : 2531 ≤ hi ∧ hi < 3449)
    (hml : marker lo = some m) (hmh : marker hi = some m) :
    let p := b.atKey (if b.z = 0 then lo else hi)
    f.Prior d t p ∧ marker p.pc = some m := by
  have he : marker (if b.z = 0 then lo else hi) = some m := by split <;> assumption
  refine ⟨H.mandatory ⟨Nat.succ_pos _,?_,?_,?_⟩,he⟩
  · rw [ht.cta]; exact b.ht
  · change (marker (if b.z = 0 then lo else hi)).isSome
    rw [he]; rfl
  · have := ht.group; have := b.hg; have := b.hz
    simp only [Block.atKey,Site.stage]
    split_ifs <;> omega

theorem Soft.sync (ht : Soft b t) (H : Trace d f) :
    f.Prior d t b.warpP ∧ marker b.warpP.pc = some .sync :=
  ht.mark H (warpPC 0) (warpPC 1) (by decide) (by decide) rfl rfl

theorem Engine.afterP (ht : Engine f c t) (H : Trace d f) (b : Block ℓ c) (last : Bool) :
    f.Prior d t (b.afterP last) ∧ marker (b.afterP last).pc = some .after := by
  have he : marker (b.afterP last).pc = some .after := by
    simp only [Block.afterP,Block.afterKey]
    rcases b.halves with h | h <;> rw [h] <;> cases last <;> split <;> rfl
  refine ⟨H.mandatory ⟨Nat.succ_pos _,?_,by rw [he]; rfl,?_⟩,he⟩
  · rw [ht.cta]; exact b.ht
  · have := ht.warp; have := b.hg; have := b.hz
    simp only [Block.afterP,Block.afterKey,Site.stage]
    split_ifs <;> omega

theorem Correction.mark (ht : Correction c t) (H : Trace d f) (b : Block ℓ c) (lo : Nat)
    (hl : 4041 ≤ lo) (hml : marker lo = some m) (hmh : marker (lo+360) = some m) :
    let p := b.tail (lo+360*b.g)
    f.Prior d t p ∧ marker p.pc = some m := by
  have he : marker (lo+360*b.g) = some m := by
    rcases b.halves with h | h <;> rw [h] <;> simp [hml,hmh]
  refine ⟨H.mandatory ⟨Nat.succ_pos _,?_,?_,?_⟩,he⟩
  · rw [ht.cta]; exact b.ht
  · change (marker (lo+360*b.g)).isSome
    rw [he]; rfl
  · have := ht.group
    simp only [Block.tail]
    split_ifs <;> first | omega | exact ⟨by omega, ht.group, trivial⟩

theorem Move.mark {row col : Nat} (h : Move f G t i e b j op row col) (H : Trace d f)
    (hop : op = .rescaleLd ∨ op = .rescaleSt)
    (lo : Nat) (hl : lo = 3571 ∨ lo = 3781 ∨ lo = 3782 ∨ lo = 3783)
    (hml : marker lo = some m) (hmh : marker (lo+229) = some m) :
    let p := b.afterKey (lo+229*b.g)
    f.Prior d t p ∧ marker p.pc = some m := by
  have he : marker (lo+229*b.g) = some m := by
    rcases b.halves with g | g <;> rw [g] <;> simp [hml,hmh]
  have hv := h.valid
  have hr : rescale (b.lane op j).pc (lo+229*b.g) := by
    rcases hop with rfl | rfl <;> simp only [Lane.valid,Block.lane,Lane.site,Lane.pc,rescale] at hv ⊢ <;>
      (try split_ifs) <;> rcases b.halves with h | h <;> omega
  have hp := H.conditional h.point.reached h.transfer hr
  exact ⟨by rcases hop with rfl | rfl <;> exact hp,he⟩

end Lachesis.FA4.Matrix
