import Proofs.FA4Clc.Matrix.Trace

/-!
# Instruction order at each half-tile

One loop visit may contain PV of one key and QK of the next.
Within a half, PV finishes reading P before QK overwrites S.
The first and last products also cover the one-key case.
-/

namespace Lachesis.FA4Clc.Proof.Block

open Front
open FA4 (Point)
open FA4.Matrix (LaneOp)

variable {ℓ : KLaunch} {w : Work ℓ} {b b' : Block w} {j k : Nat} {last : Bool} {op : LaneOp}

theorem mul_zero (b : Block w) (isO : Bool) (hj : j ≠ 0) : b.mul isO 0 < b.mul isO j := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  cases isO <;> simp only [mul,Paths.mulPC,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte] <;> split_ifs <;> omega

theorem mul_before (isO : Bool) (h : b.phase < b'.phase) : b.mul isO j < b'.mul isO k := by
  rcases phase_lt h with ht | ⟨ht,hz⟩
  · exact Or.inl (Nat.succ_lt_succ ht)
  · exact Or.inr ⟨congrArg Nat.succ ht,.inl (Nat.add_lt_add_right hz _)⟩

theorem qk_commit (hj : j < 8) (hg : b.g = b'.g) (h : b.phase ≤ b'.phase) :
    b.mul false j < b'.commitS := by
  have self : b'.mul false j < b'.commitS := by
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [mul,Paths.mulPC,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte,commitS,atKey]
    split <;> omega
  rcases lt_or_eq_of_le h with h | h
  · exact Point.trans (mul_before false h) self
  rw [phase_eq h hg]
  exact self

theorem pv_qk (hj : j < 8) (hg : b.g = b'.g) (h : b.phase < b'.phase) :
    b.mul true j < b'.mul false k := by
  rcases phase_lt h with ht | ⟨ht,hz⟩
  · exact Or.inl (Nat.succ_lt_succ ht)
  refine Or.inr ⟨congrArg Nat.succ ht,?_⟩
  have hz' := b'.hz
  have h' := b.hg
  have hs := congrArg w.extra ht
  simp only [mul,Paths.mulPC,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true,Nat.add_zero]
  split_ifs <;> omega

theorem pv_commit (hj : j < 8) (hg : b.g = b'.g) (h : b.phase ≤ b'.phase) :
    b.mul true j < b'.commitO := by
  rcases phase_le h with ht | ⟨ht,-⟩
  · exact Or.inl (Nat.succ_lt_succ ht)
  refine Or.inr ⟨congrArg Nat.succ ht,?_⟩
  have := b.hz
  have hs := congrArg w.extra ht
  simp only [mul,Paths.mulPC,beq_iff_eq,decide_eq_true_eq,↓reduceIte,Bool.toNat_true,commitO,tail]
  split_ifs <;> omega

theorem wait_after (b : Block w) (last : Bool) : b.waitP last < b.afterP last := by
  have := b.hg
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [waitP,afterP,afterKey]
  split_ifs <;> omega

theorem after_mul (b : Block w) (hj : last = true → 6 ≤ j) :
    b.afterP last < b.mul true j := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [afterP,afterKey,mul,Paths.mulPC,decide_eq_true_eq,↓reduceIte]
  split_ifs <;> first | omega | (have := hj (by assumption); omega)

theorem after_qk (hg : b.g = b'.g) (h : b.phase < b'.phase) (last : Bool) :
    b.afterP last < b'.mul false k :=
  Point.trans (after_mul (j := 7) _ (by omega)) (pv_qk (by decide) hg h)

theorem start_mul (b : Block w) (o : Bool) (j : Nat) :
    (⟨b.tile+1,0,873⟩ : Point) < b.mul o j := by
  refine Or.inr ⟨rfl,?_⟩
  cases o <;> simp only [mul,Paths.mulPC,beq_iff_eq,decide_eq_true_eq,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true]
    <;> split_ifs <;> omega

theorem wait_afterS (b : Block w) : b.waitS < b.afterS := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [waitS,afterS,atKey,softPC]
  split_ifs <;> omega

theorem afterS_lane (b : Block w) (j : Nat) (hy : op.output = false) :
    b.afterS < b.lane op j := by
  cases op <;> simp [LaneOp.output] at hy <;>
    refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩ <;>
    simp only [afterS,lane,atKey,softPC] <;> split_ifs <;> omega

theorem afterO_lane (b : Block w) (j : Nat) (hz : b.z+1 = 1+w.extra b.tile) :
    b.afterO < b.lane .drain j := by
  refine Or.inr ⟨rfl,.inr ⟨hz.symm,?_⟩⟩
  simp only [afterO,tail,lane,afterKey]
  omega

theorem afterRescale_lane (b : Block w) (j : Nat) (hy : op = .rescaleLd ∨ op = .rescaleSt) :
    b.afterRescale < b.lane op j := by
  rcases hy with rfl | rfl <;> refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩ <;>
    simp only [afterRescale,lane,afterKey] <;> (try split_ifs) <;> omega

theorem done_ready (b : Block w) : b.done < b.ready := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [done,ready,atKey,softPC]
  split_ifs <;> omega

theorem doneLate_warp (b : Block w) : b.doneLate < b.warpP := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [doneLate,warpP,atKey,softPC]
  split_ifs <;> omega

theorem warp_late (b : Block w) : b.warpP < b.late := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [warpP,late,atKey,softPC]
  split_ifs <;> omega

theorem wait_ready (b : Block w) : b.waitS < b.ready := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [waitS,ready,atKey,softPC]
  split_ifs <;> omega

theorem wait_bar (b : Block w) : b.waitS < b.barS := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [waitS,barS,atKey,softPC]
  split_ifs <;> omega

end Lachesis.FA4Clc.Proof.Block
