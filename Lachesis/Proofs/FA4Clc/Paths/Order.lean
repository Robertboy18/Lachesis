import Proofs.FA4Clc.Paths.Book
import Proofs.FA4Clc.Routing.Turns

/-! # Strict order of all recorded positions, including the final drain -/

namespace Lachesis.FA4Clc.Proof.Paths

open Front Flow.Barriers.Walk
open FA4 (Point)

variable {ℓ : KLaunch} {ρ : Flow.Valuation} {t i z k : Nat} {w : Work ℓ} {s : Slot} {won first : Bool} {r : Row}

theorem valid_rows (_v : Routing.visits w i z) : rowAt w i z ∈ rows := by
  unfold rowAt
  split
  · split
    · decide
    split
    · by_cases m : z ≤ w.masks i
      · simp [m,show z ≠ w.masks i + 1 by omega,rows]
      cases he : decide (z = w.masks i+1) <;> simp [m,rows]
    cases decide (w.extra i ≤ w.masks i) <;> decide
  decide

private theorem checked :
    ∀ (t : Fin 512) (won : Bool), ∀ r ∈ rows,
      (r.pcs t won).Pairwise (· < ·) ∧ ∀ pc ∈ r.pcs t won, recorder.keep pc := by
  native_decide

private theorem ordered (lt : t < 512) (hr : r ∈ rows) :
    (batch i z ρ (entries t won r first k)).Pairwise (fun a b => a.pt < b.pt) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_map.mpr
  apply (checked ⟨t,lt⟩ won r hr).1.imp
  intro a b ab
  change Point.Lt _ _
  exact .inr ⟨rfl,.inr ⟨rfl,ab⟩⟩

theorem marked (lt : t < 512) (mem : s ∈ book w t won) : recorder.keep s.pt.pc := by
  obtain ⟨⟨_|i,z,pc⟩,vs⟩ := s
  · have h := (contains.mp mem).1
    exact (checked ⟨t,lt⟩ won .initial List.mem_cons_self).2 _ h.2
  have h := (contains.mp mem).1
  exact (checked ⟨t,lt⟩ won _ (valid_rows h.1)).2 _ h.2

private theorem coords {a : List (Record Flow.Term)} (mem : s ∈ batch i z ρ a) :
    s.pt.outer = i ∧ s.pt.inner = z := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl⟩

theorem order (w : Work ℓ) (won : Bool) (lt : t < 512) :
    (book w t won).Pairwise (fun u v => u.pt < v.pt) := by
  have eq : book w t won = opening w t won ++
      (Routing.turns w).flatMap (fun j => page w t won j.1 j.2) := by
    simp [book,Routing.turns,List.flatMap_assoc,List.flatMap_map]
    rfl
  rw [eq,List.pairwise_append,List.pairwise_flatMap]
  refine ⟨ordered lt List.mem_cons_self,⟨?_,?_⟩,?_⟩
  · rintro ⟨i,z⟩ hi
    exact ordered lt (valid_rows (Routing.mem_turns.mp hi))
  · apply (Routing.turns_order w).imp
    rintro ⟨i,z⟩ ⟨j,y⟩ lt a ha b hb
    obtain ⟨ao,ai⟩ := coords ha
    obtain ⟨bo,bi⟩ := coords hb
    change i < j ∨ i = j ∧ z < y at lt
    change Point.Lt _ _
    unfold Point.Lt
    rw [ao,ai,bo,bi]
    dsimp
    omega
  intro a ha b hb
  obtain ⟨⟨i,z⟩,_,mem⟩ := List.mem_flatMap.mp hb
  change Point.Lt _ _
  left
  rw [(coords ha).1,(coords mem).1]
  exact Nat.zero_lt_succ _

end Lachesis.FA4Clc.Proof.Paths
