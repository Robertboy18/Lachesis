import Proofs.FA4.Schedule

/-!
# Positions in a role's run

An instruction's position is its visits to the two enclosing loops and its decoded program counter. Both loops have a peeled first part. Zero in the outer counter denotes the entry. The last value is reserved for the drain after the last tile. Within a tile the inner counter is zero before the back-edge loop, successor of the iteration there, and `keys` in the tile's tail. Branches other than the two back edges go forward.
-/

namespace Lachesis.FA4

open Lachesis.Front

abbrev Thread (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads

structure Point where
  outer : Nat
  inner : Nat
  pc : Nat
  deriving DecidableEq, Repr

namespace Point

def Lt (x y : Point) : Prop :=
  x.outer < y.outer ∨ x.outer = y.outer ∧ (x.inner < y.inner ∨ x.inner = y.inner ∧ x.pc < y.pc)

instance : LT Point := ⟨Lt⟩
instance (p q : Point) : Decidable (p < q) := by change Decidable (Lt _ _); unfold Lt; infer_instance

theorem trans {p q r : Point} (h : p < q) (h' : q < r) : p < r := by
  change Lt _ _ at h h' ⊢
  unfold Lt at *
  omega

theorem irrefl (p : Point) : ¬p < p := by change ¬Lt p p; simp [Lt]

theorem trichotomy (p q : Point) : p < q ∨ p = q ∨ q < p := by
  change Lt p q ∨ p = q ∨ Lt q p
  cases p; cases q
  simp only [Lt, mk.injEq]
  omega

/-- Number the instruction slots, charging a single traversal of the code for the entry and one for the drain. -/
def index (keys length : Nat) (p : Point) : Nat :=
  ((p.outer - 1) * (keys + 1) + p.inner + min p.outer 1) * length + p.pc

def InRange (ℓ : KLaunch) (c n : Nat) (p : Point) : Prop :=
  p.pc < n ∧ p.outer ≤ passes ℓ c + 1 ∧ p.inner ≤ keys ℓ ∧
    (p.outer = 0 ∨ p.outer = passes ℓ c + 1 → p.inner = 0)

theorem index_lt {ℓ : KLaunch} {c n : Nat} {p q : Point} (hp : p.InRange ℓ c n) (h : p < q) :
    p.index (keys ℓ) n < q.index (keys ℓ) n := by
  change Lt p q at h
  have next (ho : p.outer < q.outer) :
      (p.outer - 1) * (keys ℓ + 1) + p.inner + min p.outer 1 <
        (q.outer - 1) * (keys ℓ + 1) + q.inner + min q.outer 1 := by
    by_cases hz : p.outer = 0
    · have hi := hp.2.2.2 (.inl hz)
      rw [hz, hi, Nat.zero_sub, Nat.zero_mul]; omega
    · have hh := Nat.mul_le_mul_right (keys ℓ + 1) (by omega : (p.outer-1) + 1 ≤ q.outer - 1)
      rw [Nat.succ_mul] at hh
      have hi := hp.2.2.1
      omega
  unfold index
  rcases h with h | ⟨ho, h | ⟨i, j⟩⟩
  · have he := Nat.mul_le_mul_right n (next h)
    rw [Nat.succ_mul] at he
    have := hp.1
    omega
  · rw [ho]
    have he := Nat.mul_le_mul_right n
      (show (q.outer - 1) * (keys ℓ + 1) + p.inner + min q.outer 1 <
        (q.outer - 1) * (keys ℓ + 1) + q.inner + min q.outer 1 by omega)
    rw [Nat.succ_mul] at he
    have := hp.1
    omega
  · rw [ho, i]
    exact Nat.add_lt_add_left j _

theorem index_bound {d : KDecoded} {ℓ : KLaunch} {c n : Nat} {p : Point} (hc : Contract ℓ d)
    (hp : p.InRange ℓ c n) : p.index (keys ℓ) n < n * (tiles ℓ + 1) * (2^24 + 1) := by
  have h : (p.outer - 1) * (keys ℓ + 1) + p.inner + min p.outer 1 < (tiles ℓ + 1) * (2^24 + 1) := by
    have hb := hc.passes_le c
    have hk := keys_range ℓ
    obtain ⟨-, ho, hi, he⟩ := hp
    rw [Nat.succ_mul]
    by_cases hi' : p.outer = passes ℓ c + 1
    · have hm := Nat.mul_le_mul (by omega : p.outer - 1 ≤ tiles ℓ) (by omega : keys ℓ + 1 ≤ 2^24 + 1)
      have := he (.inr hi')
      omega
    by_cases hz : p.outer = 0
    · rw [hz, Nat.zero_sub, Nat.zero_mul]; omega
    · have hm := Nat.mul_le_mul (by omega : (p.outer - 1) + 1 ≤ tiles ℓ) (by omega : keys ℓ + 1 ≤ 2^24 + 1)
      rw [Nat.succ_mul] at hm
      omega
  have he := Nat.mul_le_mul_right n h
  rw [Nat.succ_mul] at he
  unfold index
  rw [Nat.mul_assoc, Nat.mul_comm n]
  have := hp.1
  omega

end Point

end Lachesis.FA4
