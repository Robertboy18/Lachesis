import Proofs.FA4.Matrix.Sites

/-! # Layout of the lane reads of a score row -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {c j : Nat} {t : Thread ℓ} {b : Block ℓ c}

theorem Soft.score_layout (h : Soft b t) (hj : j < 4) :
    transferAt ℓ t (b.lane .score j) ∧ (b.lane .score j).pc < 3572 ∧
    laneCol t.2 (b.lane .score j).pc = 128*b.g+32*j ∧
    laneN (b.lane .score j).pc = 32 ∧ laneStore (b.lane .score j).pc = false := by
  have hp : (b.lane .score j).pc < 3572 := by
    simp only [Block.lane,Lane.site,Lane.pc]
    split <;> omega
  have ix (u : Nat) : Lane.ofPC u (b.lane .score j).pc = ⟨.score,u/128,j⟩ := by
    generalize hpc : (b.lane .score j).pc = n
    simp only [Block.lane,Lane.site,Lane.pc] at hpc
    rw [Lane.ofPC]
    split at hpc
    · rw [ite_eq_left (by omega : n < 2355)]
      exact congrArg (Lane.mk .score (u/128)) (by omega)
    · rw [ite_eq_right (by omega : ¬n < 2355),ite_eq_right (by omega : ¬n < 2533),
        ite_eq_left (by omega : n < 3269)]
      exact congrArg (Lane.mk .score (u/128)) (by omega)
  refine ⟨⟨by rw [h.cta]; exact b.ht,?_⟩,hp,?_,?_,?_⟩
  · simp only [LaneSite,ix,laneKey,hp,↓reduceIte,h.group]
    exact ⟨Nat.succ_pos _,⟨b.hz,b.hg,h.group,hj⟩,by simp [Block.lane,Lane.site]⟩
  · rw [laneCol,ix,h.group]; rfl
  · rw [laneN,ix]; rfl
  · rw [laneStore,ix]; rfl

#print axioms Soft.score_layout

end Lachesis.FA4.Matrix
