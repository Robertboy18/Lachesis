import Proofs.FA4.Protocol.Ring

/-! # A pending ring query holds one seat of its successor phase -/

namespace Lachesis.FA4.Protocol

open Site

variable {n k t r i j pc : Nat} {p : Point}

theorem protect_copy (hg : Guards t p (copySlot k r 0)) :
    Protected n k t p (.mb (ring 32 r)) (r/3) :=
  .direct (by rw [copy_slot]; exact hg)

theorem protect_release (hk : 0 < k) (hg : Guards t p (copySlot k r 0)) :
    Protected n k t p (.mb (ring 56 r)) (r/3) := by
  apply Protected.first hk
  rw [release_slot]
  intro ha
  apply Chain.next (ring_consumed hk (release_tile ha))
  rw [copy_slot]
  exact .here hg

theorem protect_consumer (hk : 0 < k) (hg : Guards t p (releaseSlot k r)) :
    Protected n k t p (.mb (ring 32 r)) (r/3+1) := by
  apply Protected.first hk
  have hg' (b : Nat) : ring b (r+3) = ring b r := by unfold ring; omega
  have hm : (r+3)/3 = r/3+1 := by omega
  rw [← hg' 32,← hm,copy_slot]
  intro ha
  have h := (ring_inputs hk (copy_tile ha) 0).2
  rw [hg',hm] at h
  apply Chain.next h
  rw [release_slot]
  exact .here hg

theorem protect_drain (hk : 0 < k) (hr : 2*(n*k) ≤ r) :
    Protected n k t p (.mb (ring 56 r)) (r/3) := by
  apply Protected.first hk
  rw [release_slot]
  intro ha
  exact ((release_tile ha).not_ge ((Nat.le_div_iff_mul_le hk).mpr (by omega))).elim

theorem guards_loader (ht : t/32 = 14) (hj : j < k) (hv : r = 2*(i*k+j) ∨ r = 2*(i*k+j)+1)
    (hp : if r%2 = 0 then pc ≤ (if j = 0 then 297 else 432)
          else pc ≤ (if j = 0 then 391 else 472)) :
    Guards t ⟨i+1,j,pc⟩ (copySlot k r 0) := by
  have he : r/2 = i*k+j := by omega
  simp only [copySlot,he,quotient i hj,remainder i hj,Guards]
  refine ⟨ht.symm,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩⟩
  dsimp
  split_ifs at hp ⊢ <;> omega

theorem guards_key (ht : t/32 = 12) (hj : j < k)
    (hp : pc = if j = 0 then 611 else 810) :
    Guards t ⟨i+1,j,pc⟩ (releaseSlot k (2*(i*k+j))) := by
  simp only [releaseSlot,show 2*(i*k+j)/2 = i*k+j by omega,quotient i hj,remainder i hj,
    show 2*(i*k+j)%2 = 0 by omega,ite_true,Guards]
  exact ⟨ht.symm,.inr ⟨rfl,.inr ⟨rfl,by dsimp; split_ifs at hp ⊢ <;> omega⟩⟩⟩

theorem guards_value (ht : t/32 = 12) (hj : 0 < j ∧ j ≤ k)
    (hp : pc = if j < k then 756 else 1000) :
    Guards t ⟨i+1,j,pc⟩ (releaseSlot k (2*(i*k+j)-1)) := by
  have h : j-1 < k := by omega
  simp only [releaseSlot,show (2*(i*k+j)-1)/2 = i*k+(j-1) by omega,quotient i h,remainder i h,
    show (2*(i*k+j)-1)%2 ≠ 0 by omega,ite_false,Guards,show j-1+1 = j by omega]
  exact ⟨ht.symm,.inr ⟨rfl,.inr ⟨rfl,by dsimp; split_ifs at hp ⊢ <;> omega⟩⟩⟩

end Lachesis.FA4.Protocol
