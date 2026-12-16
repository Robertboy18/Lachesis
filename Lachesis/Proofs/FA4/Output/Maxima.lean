import Proofs.FA4.Output.ScoreError
import Proofs.FA4.Output.InputCoords
import Proofs.Kit.Value.Round.Compare

/-!
# The finite maxima in the attention bound

The score charge (`κ`) is per query row and the V magnitude (`maxV`) is per output column.
Both take the maximum over FA4's keys of the given head and batch.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (Fmt f16)

noncomputable section

variable {ℓ : KLaunch} {d : KDecoded} {i e h b : Nat}

/-- In this range the signed count used by both error coefficients is exactly
the number of 128-key blocks, including a possible final partial block. -/
theorem TileShape.blocks_eq (hs : TileShape ℓ d) : FA4.keys ℓ = (seqK ℓ + 127) / 128 := by
  have hk := hs.keyCount
  have hn := hs.keys
  unfold seqK at hn ⊢
  unfold keyBlocks toInt at hk
  split at hk <;> omega

/-- The mean and log in the reference both have a strictly positive normalizer. -/
theorem TileShape.normalizer_pos (hs : TileShape ℓ d) (i h b : Nat) :
    0 < ∑ j ∈ Finset.range (seqK ℓ), weight f16 ℓ d i j h b :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
    ⟨0,Finset.mem_range.mpr hs.keys.1⟩

/-- Uniform magnitudes suffice to check the row budget, and any upper bound
on the scale may stand for it. Only the charge uses a floor for subnormals,
the least normal magnitude `m` of the format. The real dot product uses the
actual entries. -/
theorem κ_le {f : Fmt} {floor q k c : ℝ} {n : Nat} (hc : scale ℓ ≤ c) (hc' : 0 ≤ c)
    (hq : ∀ e < 128, |input f ℓ d 5 i e h b| ≤ q)
    (hk : ∀ j < n, ∀ e < 128, |input f ℓ d 6 j e h b| ≤ k) :
    let m := (2:ℝ) ^ (1 - (f.exponentBias : ℤ))
    κ f floor ℓ d n i h b ≤ c * max floor (128 * max q m * max k m) := by
  intro m
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have hm : 0 < m := zpow_pos (by norm_num) _
    rw [show κ f floor ℓ d 0 i h b = 0 by simp [κ,maxOver]]
    exact mul_nonneg hc' (le_max_of_le_right (by positivity))
  obtain ⟨j,hj,he⟩ := (maxOver_spec hn fun j => scale ℓ * size f floor ℓ d i j h b).1
  rw [κ,he]
  exact mul_le_mul hc (max_le_max le_rfl (charge_sum_le m hq (hk j hj)))
    ((abs_nonneg _).trans (abs_score f floor ℓ d i j h b)) hc'

/-- Every row budget is nonnegative: each size bounds an absolute value and the scale is positive. -/
theorem Values.κ_nonneg {f : Fmt} {floor : ℝ} {n : Nat} (hv : Values f ℓ d) : 0 ≤ κ f floor ℓ d n i h b := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [κ,maxOver]
  exact (mul_nonneg (Float.f32_pos hv.scale).2.le ((abs_nonneg _).trans (abs_score f floor ℓ d i 0 h b))).trans
    (le_maxOver (f := fun j => Out.scale ℓ * size f floor ℓ d i j h b) hn)

/-- With the actual maxima over the query row and key matrix, there are no
auxiliary bounds to supply. -/
theorem κ_le_max (hv : Values f16 ℓ d) (i h b : Nat) :
    let q := maxOver 128 fun e => |input f16 ℓ d 5 i e h b|
    let k := maxOver (seqK ℓ) fun j => maxOver 128 fun e => |input f16 ℓ d 6 j e h b|
    κ f16 0 ℓ d (seqK ℓ) i h b ≤ scale ℓ * 128 * max q (1/2^14) * max k (1/2^14) := by
  intro q k
  have hκ := κ_le (floor := 0) (q := q) (k := k) (n := seqK ℓ) le_rfl (Float.f32_pos hv.scale).2.le
    (fun e he => le_maxOver (f := fun e => |input f16 ℓ d 5 i e h b|) he)
    (fun j hj e he => (le_maxOver (f := fun e => |input f16 ℓ d 6 j e h b|) he).trans
      (le_maxOver (f := fun j => maxOver 128 fun e => |input f16 ℓ d 6 j e h b|) hj))
  have hm : (2:ℝ) ^ (1 - (f16.exponentBias : ℤ)) = 1/2^14 := by change (2:ℝ)^(-14:ℤ) = _; norm_num
  dsimp only at hκ
  rw [hm,max_eq_right (show (0:ℝ) ≤ 128 * max q (1/2^14) * max k (1/2^14) by positivity)] at hκ
  linarith only [hκ]

end

#print axioms maxOver_spec
#print axioms κ_le
#print axioms κ_le_max
#print axioms Values.κ_nonneg

end Lachesis.FA4.Out
