import Proofs.FA4.Protocol.RingGuard

/-!
# Q uses one full/empty pair per half tile

At the drain, Q1's final expect is after a wait on the empty word. The
return path through the last commit recovers the preceding full wait.
-/

namespace Lachesis.FA4.Protocol

open Site

variable {n k b m j t : Nat} {p : Point}

theorem q_commit_bound (hb : b = 0 ∨ b = 8)
    (ha : Realized n k (slot n k (.mb (b+16)) m j)) : m < n := by
  rcases hb with rfl|rfl <;> simp [slot] at ha <;> exact ha.elect (by intros; rfl)

theorem q_load_bound (hb : b = 0 ∨ b = 8)
    (ha : Realized n k (slot n k (.mb b) m j)) : m < n ∨ b = 8 ∧ m = n := by
  rcases hb with rfl|rfl
  · simp [slot] at ha
    exact .inl (ha.elect (by intros; split_ifs <;> rfl))
  · by_cases he : m = n
    · exact .inr ⟨rfl,he⟩
    simp [slot,he] at ha
    exact .inl (ha.elect (by intros; split_ifs <;> rfl))

theorem q_load (hb : b = 0 ∨ b = 8) (hm : m < n) (k j : Nat) :
    BeforeSlot n k (.mb b) m (slot n k (.mb b) m j) ∧
    BeforeSlot n k (.mb (b+16)) m (slot n k (.mb b) m j) := by
  rcases hb with rfl|rfl <;> simp [slot,hm.ne] <;> constructor
  · rintro u win p ⟨ht,_,rfl⟩
    exact ⟨⟨m+1,0,326⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by dsimp; split_ifs <;> omega⟩⟩,
      by rw [loader_site hm ht (by rfl)]; rfl,rfl⟩
  · rintro u win p ⟨ht,_,rfl⟩
    exact ⟨⟨m+1,0,327⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by dsimp; split_ifs <;> omega⟩⟩,
      by rw [loader_site hm ht (by rfl)]; rfl,rfl⟩
  · rintro u win p ⟨ht,_,rfl⟩
    exact ⟨⟨m+1,0,358⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by dsimp; split_ifs <;> omega⟩⟩,
      by rw [loader_site hm ht (by rfl)]; rfl,rfl⟩
  · rintro u win p ⟨ht,_,rfl⟩
    exact ⟨⟨m+1,0,359⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by dsimp; split_ifs <;> omega⟩⟩,
      by rw [loader_site hm ht (by rfl)]; rfl,rfl⟩

theorem q_commit (hb : b = 0 ∨ b = 8) (hk : 0 < k) (hm : m < n) (j : Nat) :
    BeforeSlot n k (.mb b) (m+1) (slot n k (.mb (b+16)) m j) := by
  rcases hb with rfl|rfl <;> simp [slot] <;> rintro u win p ⟨ht,_,rfl⟩
  · exact ⟨⟨m+1,0,607⟩,.wait _ _,.inr ⟨rfl,.inl hk⟩,by rw [mma_site hm ht (by rfl)]; rfl,rfl⟩
  · exact ⟨⟨m+1,0,678⟩,.wait _ _,.inr ⟨rfl,.inl hk⟩,by rw [mma_site hm ht (by rfl)]; rfl,rfl⟩

theorem q_empty (hb : b = 0 ∨ b = 8) (ha : Realized n k (slot n k (.mb b) m j)) :
    BeforeSlot n k (.mb (b+16)) m (slot n k (.mb b) m j) := by
  rcases q_load_bound hb ha with hm|⟨rfl,rfl⟩
  · exact (q_load hb hm k j).2
  simp [slot]
  rintro u win p ⟨ht,_,rfl⟩
  exact ⟨⟨m+1,0,548⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩,by simp [siteAt,drain,ht],rfl⟩

theorem reuse_q (hb : b = 0 ∨ b = 8) (hk : 0 < k) (ha : Realized n k (slot n k (.mb b) (m+1) j)) :
    Reuse n k (.mb b) (m+1) j := by
  rcases q_load_bound hb ha with hm|⟨_,he⟩
  · exact .here (q_load hb hm k j).1
  · exact Chain.next (q_empty hb ha) (.here (q_commit hb hk (by omega) _))

theorem reuse_q_commit (hb : b = 0 ∨ b = 8) (hk : 0 < k)
    (ha : Realized n k (slot n k (.mb (b+16)) m j)) : Reuse n k (.mb (b+16)) m j := by
  have hm := q_commit_bound hb ha
  exact Chain.next (q_commit hb hk hm j) (.here (q_load hb hm k 0).2)

theorem protect_q_commit (hb : b = 0 ∨ b = 8) (hk : 0 < k)
    (hg : Guards t p (slot n k (.mb b) m 0)) :
    Protected n k t p (.mb (b+16)) m :=
  .first hk fun ha => .next (q_commit hb hk (q_commit_bound hb ha) 0) (.here hg)

theorem protect_q_consumer (hb : b = 0 ∨ b = 8) (hk : 0 < k)
    (hg : Guards t p (slot n k (.mb (b+16)) m 0)) :
    Protected n k t p (.mb b) (m+1) :=
  .first hk fun ha => .next (q_empty hb ha) (.here hg)

theorem protect_q_drain (hk : 0 < k) (p : Point) (n t : Nat) :
    Protected n k t p (.mb 24) n :=
  .first hk fun ha => ((q_commit_bound (.inr rfl : 8 = 0 ∨ 8 = 8) ha).false).elim

end Lachesis.FA4.Protocol
