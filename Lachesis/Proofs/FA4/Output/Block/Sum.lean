import Proofs.FA4.Output.Block.Chains

/-!
# The executed denominator reduction

Index the four independent arms by a and the two packed lanes by i.
Together they reduce the residue classes 2*a+i modulo eight. Only the
low lane of the first arm includes the rescale product.
-/

namespace Lachesis.FA4.Out.Softmax

open Finset (range)
open Lachesis.Float (f32 SumEstimate)

namespace Sum

private theorem spread (x : Nat → ℝ) (j : Nat) :
    (∑ k ∈ range j, x (2*(4*k+0)+0)) + (∑ k ∈ range j, x (2*(4*k+1)+0)) +
    ((∑ k ∈ range j, x (2*(4*k+2)+0)) + (∑ k ∈ range j, x (2*(4*k+3)+0))) +
    ((∑ k ∈ range j, x (2*(4*k+0)+1)) + (∑ k ∈ range j, x (2*(4*k+1)+1)) +
    ((∑ k ∈ range j, x (2*(4*k+2)+1)) + (∑ k ∈ range j, x (2*(4*k+3)+1)))) =
      ∑ k ∈ range (8*j), x k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,Finset.sum_range_add]
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,← ih,mul_add,← mul_assoc]
    ring_nf

private noncomputable def partialSum (P : Nat → Nat) (x : ℝ) (i a : Nat) : ℝ :=
  (if a = 0 ∧ i = 0 then x else 0) +
    ∑ k ∈ range 16, val f32 (P (2*(4*k+a)+i))

private noncomputable def laneSum (P : Nat → Nat) (x : ℝ) (i : Nat) : ℝ :=
  partialSum P x i 0 + partialSum P x i 1 + (partialSum P x i 2 + partialSum P x i 3)

private theorem regroup (P : Nat → Nat) (x : ℝ) :
    laneSum P x 0 + laneSum P x 1 = x + ∑ k ∈ range 128, val f32 (P k) := by
  have h := spread (fun k => val f32 (P k)) 16
  rw [show 8*16 = 128 by rfl] at h
  rw [← h]
  simp only [laneSum,partialSum,Nat.succ_ne_zero,and_true,and_false,
    ↓reduceIte,zero_add]
  ring

variable {P : Nat → Nat} {prev factor z i : Nat} {p : Bool}

private theorem packed_sum (hi : i < 2)
    (hp : (f32.ex false prev).fin = true) (hf : (f32.ex false factor).fin = true)
    (hl : 0 ≤ val f32 prev*val f32 factor) (hu : val f32 prev*val f32 factor ≤ 2^64)
    (hz : p = true → val f32 prev = 0)
    (h : ∀ k < 128, P k < 2^32 ∧ (f32.ex false (P k)).fin = true ∧
      0 ≤ val f32 (P k) ∧ val f32 (P k) ≤ 257) :
    Lane i 19 135 (laneSum P (val f32 prev*val f32 factor) i)
      ((packed .add).image (inputs AluOp.image p (initial AluOp.image {prev} {factor} {0})
        (fun k => {cat 32 (P (2*k+1)) (P (2*k))}))) := by
  have q (a : Nat) (ha : a < 4) := arm hi ha hp hf hl hu hz h 15 le_rfl
  exact ((q 0 (by decide)).add (q 1 (by decide)) hi (by decide) (by decide)).add
    ((q 2 (by decide)).add (q 3 (by decide)) hi (by decide) (by decide)) hi (by decide) (by decide)

end Sum

theorem RowSum.error {P : Nat → Nat} {prev factor z : Nat} {p : Bool}
    (h : RowSum p prev factor P z)
    (hp : (f32.ex false prev).fin = true) (hf : (f32.ex false factor).fin = true)
    (hl : 0 ≤ val f32 prev*val f32 factor) (hu : val f32 prev*val f32 factor ≤ 2^64)
    (hz : p = true → val f32 prev = 0)
    (hw : ∀ k < 128, P k < 2^32 ∧ (f32.ex false (P k)).fin = true ∧
      0 ≤ val f32 (P k) ∧ val f32 (P k) ≤ 257) :
    let W := val f32 factor*val f32 prev+∑ k ∈ range 128, val f32 (P k)
    (f32.ex false z).fin = true ∧ 0 ≤ val f32 z ∧
      (W = 0 → val f32 z = 0) ∧ |val f32 z-W| ≤ 21/2^24*W + 1/2^138 := by
  obtain ⟨u,hm,ha⟩ := h
  have q (i : Nat) (hi : i < 2) := Sum.packed_sum hi hp hf hl hu hz hw u hm
  have hq := (q 0 (by decide)).add (q 1 (by decide)) ha (by decide) (by decide)
  rw [Sum.regroup,mul_comm] at hq
  refine ⟨hq.finite,hq.nonneg,hq.zero,hq.error.trans ?_⟩
  norm_num
  linarith only [hq.positive]

#print axioms RowSum.error

end Lachesis.FA4.Out.Softmax
