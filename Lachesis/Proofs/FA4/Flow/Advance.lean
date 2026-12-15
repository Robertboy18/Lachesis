import Proofs.FA4.Flow.Slice

/-! # Reduction of the counters to the finite test cases -/

namespace Lachesis.FA4.Cut.Slice

variable {n k t : Nat} {s : Slice} {w : Bool}

theorem Valid.current (hs : s.Valid n k t) (ha : s.o ≤ n) (hp : 0 < s.o) :
    s.stage n k = .peel ∧ s.j = 0 ∨
    s.stage n k = .loop ∧ 0 < s.j ∧ s.j < k ∧ multi t ∨
    s.stage n k = .tail ∧ s.j = k ∧ 0 < s.j ∧ multi t := by
  simp only [stage, ite_eq_right (Nat.ne_of_gt hp), ite_eq_right (not_lt_of_ge ha)]
  obtain ⟨_,hj,_,hh⟩ := hs
  split_ifs <;> simp <;> grind

theorem Valid.advance (hs : s.Valid n k t) (hk : 0 < k) (ha : s.o ≤ n) :
    (s.frame n k t w).advance (s.go n k t) = (s.next n k t).frame n k t w := by
  by_cases ho : s.o = 0
  · have hj : s.j = 0 := by have := hs.2.2.2; omega
    by_cases ht : t < 480
    · cases n <;> simp [Slice.next,Slice.frame,Frame.advance,ho,hj,go,stage,ht]
    · have he : period t = 1 := by unfold period; split_ifs <;> omega
      simp [Slice.next,Slice.frame,Frame.advance,ho,hj,go,stage,ht,he]
      omega
  have hp : 0 < s.o := Nat.pos_of_ne_zero ho
  have ht := hs.2.2.1 hp ha
  have hinc : ((s.o - 1) % 2 + 1) % 2 = s.o % 2 := by rw [Nat.mod_add_mod]; congr 1; omega
  have hn (h : s.next n k t = ⟨s.o+1,0⟩)
      (hu : ((s.o-1)*k+s.j)%period t = s.o*k%period t)
      (hs' : s.stage n k = .tail ∨ s.stage n k = .peel ∧ t/32 = 13) : _ :=
    show (s.frame n k t w).advance (s.go n k t) = (s.next n k t).frame n k t w from by
      have hstage : (Slice.mk (s.o+1) 0).stage n k = if s.o < n then .peel else .drain := by
        simp only [stage]
        split_ifs <;> first | rfl | omega
      rcases hs' with h' | ⟨h',hw⟩
      · simp [h,Slice.frame,hstage,Frame.advance,go,h',ht,hu,hinc]
      · simp [h,Slice.frame,hstage,Frame.advance,go,h',ht,hu,hinc,hw]
  have hm (h : s.next n k t = ⟨s.o,s.j+1⟩)
      (hj : s.j < k) (hrole : multi t)
      (hs' : s.stage n k = .peel ∧ s.j = 0 ∨ s.stage n k = .loop ∧ 0 < s.j) : _ :=
    show (s.frame n k t w).advance (s.go n k t) = (s.next n k t).frame n k t w from by
      have hstage : (Slice.mk s.o (s.j+1)).stage n k =
          if s.j+1 < k then .loop else .tail := by
        simp only [stage]
        split_ifs <;> first | rfl | omega
      have hne : t/32 ≠ 13 := by simp [multi] at hrole; omega
      rcases hs' with ⟨h',hz⟩ | ⟨h',hz⟩
      · simp [h,Slice.frame,Frame.advance,go,ht,hne,Nat.mod_add_mod,hz,stage,ho,
          not_lt_of_ge ha]
        split_ifs <;> first | rfl | omega
      · simp [h,Slice.frame,Frame.advance,go,h',ht,hne,Nat.mod_add_mod,hstage,Nat.add_assoc,
          show (s.j == 0) = false from beq_eq_false_iff_ne.mpr (by omega)]
  rcases hs.current ha hp with ⟨hstage,hj⟩ | ⟨hstage,hp',hj,hrole⟩ | ⟨hstage,hj,-⟩
  · by_cases he : t/32 = 13
    · have hr : ¬multi t := by simp [multi]; omega
      have hu : period t = 1 := by unfold period; split_ifs <;> omega
      exact hn (by simp [Slice.next,ho,hr]) (by rw [hu]; omega) (.inr ⟨hstage,he⟩)
    · have hr : multi t := by simp [multi]; omega
      exact hm (by simp [Slice.next,ho,hj,hr,hk]) (by omega) hr (.inl ⟨hstage,hj⟩)
  · exact hm (by simp [Slice.next,ho,hrole,hj]) hj hrole (.inr ⟨hstage,hp'⟩)
  · apply hn (by simp [Slice.next,ho,hj]) _ (.inl hstage)
    rw [hj,← Nat.succ_mul, show (s.o-1).succ = s.o by omega]

end Lachesis.FA4.Cut.Slice
