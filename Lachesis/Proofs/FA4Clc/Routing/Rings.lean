import Proofs.FA4Clc.Routing.Visits

/-!
# K and V on the three shared slots

The loader sends K and then V. The matrix engine receives V at its next
visit. A positive representative of the six-key cycle gives the same
slot and the same difference from the cut's whole phase count.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open FA4.Site (ring)

theorem base_full (i k j : Nat) : base i k (.mb (ring 32 j)) = ↑(2*k/3) := by
  have lo : ¬ring 32 j < 32 := by unfold ring; omega
  have hi : ring 32 j < 80 := by unfold ring; omega
  simp only [base,ite_eq_right lo,ite_eq_left hi]

theorem base_empty (i k j : Nat) : base i k (.mb (ring 56 j)) = ↑(2*k/3) := by
  have lo : ¬ring 56 j < 32 := by unfold ring; omega
  have hi : ring 56 j < 80 := by unfold ring; omega
  simp only [base,ite_eq_right lo,ite_eq_left hi]

private theorem translate {k x j : Nat} (eq : x + 4*(k/6)*3 = j + 4*3) :
    x%3 = j%3 ∧
    (↑(x/3) : Int) - ↑(2*(k%6+6)/3) = ↑(j/3) - ↑(2*k/3) := by
  have epoch : 2*(k%6+6) + 4*(k/6)*3 = 2*k + 4*3 := by omega
  have rem := congrArg (fun n : Nat => n%3) eq
  have lhs := congrArg (fun n : Nat => n/3) eq
  have rhs := congrArg (fun n : Nat => n/3) epoch
  simp only [Nat.add_mul_mod_self_right] at rem
  simp only [Nat.add_mul_div_right _ _ (by decide : 0 < 3)] at lhs rhs
  exact ⟨rem,by omega⟩

theorem ring_here (b k : Nat) :
    ring b (2*(k%6+6)) = ring b (2*k) := by
  unfold ring
  rw [(translate (k := k) (x := 2*(k%6+6)) (j := 2*k) (by omega)).1]

theorem ring_next (b k u : Nat) :
    ring b (2*(k%6+6)+u) = ring b (2*k+u) := by
  unfold ring
  rw [(translate (k := k) (x := 2*(k%6+6)+u) (j := 2*k+u) (by omega)).1]

theorem ring_past (b k : Nat) :
    ring b (2*((k+1)%6+6)-1) = ring b (2*k+1) := by
  unfold ring
  rw [(translate (k := k+1) (x := 2*((k+1)%6+6)-1) (j := 2*k+1) (by omega)).1]

theorem next_phase (k u : Nat) :
    (↑((2*(k%6+6)+u)/3) : Int) - ↑(2*(k%6+6)/3) = ↑((2*k+u)/3) - ↑(2*k/3) :=
  (translate (k := k) (x := 2*(k%6+6)+u) (j := 2*k+u) (by omega)).2

theorem past_phase (k : Nat) :
    (↑((2*((k+1)%6+6)-1)/3) : Int) - ↑(2*((k+1)%6+6)/3) =
      ↑((2*k+1)/3) - ↑(2*(k+1)/3) :=
  (translate (k := k+1) (x := 2*((k+1)%6+6)-1) (j := 2*k+1) (by omega)).2

end Lachesis.FA4Clc.Proof.Routing
