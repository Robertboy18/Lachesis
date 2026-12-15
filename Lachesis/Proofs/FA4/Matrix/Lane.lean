import Proofs.FA4.Matrix.Operands
import Proofs.Kit.Matrix.Lane

/-!
# Bounds for every FA4 lane transfer
-/

namespace Lachesis.FA4.Matrix

variable {B t i z : Nat} {p : Point} {a : Lane}

theorem Lane.ofPC_op (t pc : Nat) : (ofPC t pc).op = (ofPC 0 pc).op := by
  unfold ofPC
  repeat' first | rfl | split

theorem Lane.valid.bounds (h : a.valid B t z) : a.col + a.n ≤ 512 := by
  obtain ⟨op,g,j⟩ := a
  cases op <;> simp [Lane.valid, Lane.col, Lane.n] at h ⊢ <;> omega

theorem LaneSite.bound (h : LaneSite B t p) : laneCol t p.pc + laneN p.pc ≤ 512 := by
  have hb := h.2.1.bounds
  unfold Lane.n at hb
  rw [Lane.ofPC_op] at hb
  exact hb

theorem LaneSite.size {n : Nat} (h : LaneSite B t p) (hn : n = laneN p.pc) : laneCol t p.pc + n ≤ 512 :=
  hn.symm ▸ h.bound

theorem LaneSite.mod_addr (h : LaneSite B t p) :
    (laneAddr t p.pc + 0) % 2^32 = 2^16 * (32 * (t / 32 % 4)) + laneCol t p.pc := by
  unfold laneAddr
  rw [Nat.mod_eq_of_lt (by have := h.bound; omega), Nat.add_zero]

end Lachesis.FA4.Matrix
