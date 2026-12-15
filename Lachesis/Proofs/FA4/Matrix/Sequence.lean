import Proofs.FA4.Matrix.Sites

/-!
# Order within the issuing warp

A V product consumes P before the next K product overwrites the same columns. When those products are in one loop iteration, the later half's V product overlaps the earlier half's K product. Only products on the same half need the order.
-/

namespace Lachesis.FA4.Matrix.Block

open Lachesis.Front

variable {ℓ : KLaunch} {c : Nat} {b b' : Block ℓ c} {j k : Nat} {last : Bool}

theorem mul_zero (b : Block ℓ c) (isO : Bool) (hj : j ≠ 0) : b.mul isO 0 < b.mul isO j := by
  change Point.Lt _ _
  refine .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  cases isO <;> simp only [mul,Part.site,Part.pc,Part.code,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs <;> omega

theorem mul_before (isO : Bool) (h : b.phase < b'.phase) : b.mul isO j < b'.mul isO k := by
  change Point.Lt _ _
  rcases phase_lt h with ht | ⟨ht,hz⟩
  · exact .inl (Nat.succ_lt_succ ht)
  · exact .inr ⟨congrArg Nat.succ ht,.inl (Nat.add_lt_add_right hz _)⟩

theorem qk_commit (hj : j < 8) (hg : b.g = b'.g) (h : b.phase ≤ b'.phase) :
    b.mul false j < b'.commitS := by
  have self : b'.mul false j < b'.commitS := by
    change Point.Lt _ _
    refine .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
    simp only [mul,Part.site,Part.pc,Part.code,Bool.false_eq_true,↓reduceIte,
      beq_iff_eq,commitS,atKey]
    split <;> omega
  rcases lt_or_eq_of_le h with h | h
  · exact Point.trans (mul_before false h) self
  have he : b = b' := by
    have h1 := phase_le h.le
    have h2 := phase_le h.ge
    have ht : b.tile = b'.tile := by omega
    have hz : b.z = b'.z := by omega
    cases b; cases b'; congr
  rwa [he]

theorem pv_qk (hj : j < 8) (hg : b.g = b'.g) (h : b.phase < b'.phase) :
    b.mul true j < b'.mul false k := by
  change Point.Lt _ _
  rcases phase_lt h with ht | ⟨ht,hz⟩
  · exact .inl (Nat.succ_lt_succ ht)
  refine .inr ⟨congrArg Nat.succ ht,?_⟩
  have hz' := b'.hz
  have h' := b.hg
  simp only [mul,Part.site,Part.pc,Part.code,Bool.false_eq_true,↓reduceIte,
    Bool.toNat_false,Bool.toNat_true,Nat.add_zero,beq_iff_eq]
  split_ifs <;> omega

theorem pv_commit (hj : j < 8) (hg : b.g = b'.g) (h : b.phase ≤ b'.phase) :
    b.mul true j < b'.commitO := by
  change Point.Lt _ _
  rcases phase_le h with ht | ⟨ht,-⟩
  · exact .inl (Nat.succ_lt_succ ht)
  refine .inr ⟨congrArg Nat.succ ht,?_⟩
  have := b.hz
  simp only [mul,Part.site,Part.pc,Part.code,↓reduceIte,Bool.toNat_true,beq_iff_eq,commitO,tail]
  split_ifs <;> omega

theorem wait_after (b : Block ℓ c) (last : Bool) : b.waitP last < b.afterP last := by
  change Point.Lt _ _
  have := b.hg
  refine .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [waitP,afterP,afterKey]
  split_ifs <;> omega

theorem after_mul (b : Block ℓ c) (hj : last = true → 6 ≤ j) :
    b.afterP last < b.mul true j := by
  change Point.Lt _ _
  refine .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  simp only [afterP,afterKey,mul,Part.site,Part.pc,Part.code,↓reduceIte,beq_iff_eq]
  split_ifs <;> first | omega | (have := hj (by assumption); omega)

theorem after_qk (hg : b.g = b'.g) (h : b.phase < b'.phase) (last : Bool) :
    b.afterP last < b'.mul false k :=
  Point.trans (after_mul (j := 7) _ (by omega)) (pv_qk (by decide) hg h)

end Lachesis.FA4.Matrix.Block
