import Proofs.FA4.Protocol.Steps

/-! # K and V alternate on three pairs of mbarriers -/

namespace Lachesis.FA4.Protocol

open Site

variable {n k r j i seat : Nat}

theorem copy_tile (ha : Realized n k (copySlot k r seat)) : r/2/k < n := by
  unfold copySlot at ha
  dsimp only at ha
  apply ha.elect
  intro u win
  split_ifs <;> rfl

theorem release_tile (ha : Realized n k (releaseSlot k r)) : r/2/k < n := by
  unfold releaseSlot at ha
  dsimp only at ha
  split at ha <;> apply ha.elect
  all_goals intro u win; split <;> rfl

theorem split_ring (hk : 0 < k) (r : Nat) : ∃ i j, i = r/2/k ∧ j < k ∧
    (r = 2*(i*k+j) ∨ r = 2*(i*k+j)+1) := by
  refine ⟨r/2/k,r/2%k,rfl,Nat.mod_lt _ hk,?_⟩
  rw [Nat.mul_comm _ k,Nat.div_add_mod]
  omega

theorem loader_site {u pc : Nat} {win : Bool} (hi : i < n) (ht : u/32 = 14)
    (hs : stage k j pc 428 509) : siteAt n k u win ⟨i+1,j,pc⟩ = loader k i j win pc := by
  simp [siteAt,tile,hi,hs,show ¬u < 256 by omega,show ¬u < 384 by omega,show ¬u < 416 by omega,
    show ¬u < 448 by omega,show u < 480 by omega]

theorem mma_site {u pc : Nat} {win : Bool} (hi : i < n) (ht : u/32 = 12)
    (hs : stage k j pc 753 989) : siteAt n k u win ⟨i+1,j,pc⟩ = mma k i j win pc := by
  simp [siteAt,tile,hi,hs,show ¬u < 256 by omega,show ¬u < 384 by omega,show u < 416 by omega]

theorem ring_inputs (hk : 0 < k) (hi : r/2/k < n) (seat : Nat) :
    BeforeSlot n k (.mb (ring 32 r)) (r/3) (copySlot k r seat) ∧
    BeforeSlot n k (.mb (ring 56 r)) (r/3) (copySlot k r seat) := by
  obtain ⟨i,j,hi',hj,he⟩ := split_ring hk r
  rw [← hi'] at hi
  have h0 : 2*(i*k+j)/2 = i*k+j := by omega
  have h1 : (2*(i*k+j)+1)/2 = i*k+j := by omega
  rcases he with rfl|rfl
  · simp only [copySlot,h0,quotient i hj,remainder i hj,show 2*(i*k+j)%2 = 0 by omega,ite_true]
    constructor
    · rintro u win p ⟨ht,_,rfl⟩
      refine ⟨⟨i+1,j,if j = 0 then 296 else 431⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,?_,rfl⟩
      · dsimp; split_ifs <;> omega
      · rw [loader_site hi ht (by split <;> simp [stage] <;> omega)]; split <;> rfl
    · rintro u win p ⟨ht,_,rfl⟩
      refine ⟨⟨i+1,j,if j = 0 then 297 else 432⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,?_,rfl⟩
      · dsimp; split_ifs <;> omega
      · rw [loader_site hi ht (by split <;> simp [stage] <;> omega)]; split <;> rfl
  · simp only [copySlot,h1,quotient i hj,remainder i hj,show (2*(i*k+j)+1)%2 ≠ 0 by omega,ite_false]
    constructor
    · rintro u win p ⟨ht,_,rfl⟩
      refine ⟨⟨i+1,j,if j = 0 then 390 else 471⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,?_,rfl⟩
      · dsimp; split_ifs <;> omega
      · rw [loader_site hi ht (by split <;> simp [stage] <;> omega)]; split <;> rfl
    · rintro u win p ⟨ht,_,rfl⟩
      refine ⟨⟨i+1,j,if j = 0 then 391 else 472⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,?_,rfl⟩
      · dsimp; split_ifs <;> omega
      · rw [loader_site hi ht (by split <;> simp [stage] <;> omega)]; split <;> rfl

theorem ring_consumed (hk : 0 < k) (hi : r/2/k < n) :
    BeforeSlot n k (.mb (ring 32 r)) (r/3+1) (releaseSlot k r) := by
  obtain ⟨i,j,hi',hj,he⟩ := split_ring hk r
  rw [← hi'] at hi
  have h0 : 2*(i*k+j)/2 = i*k+j := by omega
  have h1 : (2*(i*k+j)+1)/2 = i*k+j := by omega
  rcases he with rfl|rfl
  · simp only [releaseSlot,h0,quotient i hj,remainder i hj,show 2*(i*k+j)%2 = 0 by omega,ite_true]
    rintro u win p ⟨ht,_,rfl⟩
    refine ⟨⟨i+1,j,if j = 0 then 611 else 810⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,?_,rfl⟩
    · dsimp; split <;> omega
    · rw [mma_site hi ht (by split <;> simp [stage] <;> omega)]; split <;> rfl
  · simp only [releaseSlot,h1,quotient i hj,remainder i hj,show (2*(i*k+j)+1)%2 ≠ 0 by omega,ite_false]
    rintro u win p ⟨ht,_,rfl⟩
    refine ⟨⟨i+1,j+1,if j+1 < k then 756 else 1000⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,?_,rfl⟩
    · dsimp; split <;> omega
    · have hsub : 2*(i*k+(j+1))-1 = 2*(i*k+j)+1 := by omega
      rw [mma_site hi ht (by split <;> simp [stage] <;> omega)]
      split <;> simp [mma,hsub]

theorem reuse_copy (hk : 0 < k) (ha : Realized n k (slot n k (.mb (ring 32 r)) (r/3) seat)) :
    Reuse n k (.mb (ring 32 r)) (r/3) seat := by
  rw [copy_slot] at ha
  rw [Reuse,copy_slot]
  exact .here (ring_inputs hk (copy_tile ha) seat).1

theorem reuse_release (hk : 0 < k) (ha : Realized n k (slot n k (.mb (ring 56 r)) (r/3) 0)) :
    Reuse n k (.mb (ring 56 r)) (r/3) 0 := by
  rw [release_slot] at ha
  rw [Reuse,release_slot]
  have hi := release_tile ha
  apply Chain.next (ring_consumed hk hi)
  rw [copy_slot]
  exact .here (ring_inputs hk hi 0).2

end Lachesis.FA4.Protocol
