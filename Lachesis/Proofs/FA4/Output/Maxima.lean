import Proofs.FA4.Output.ScoreError
import Proofs.FA4.Output.InputCoords
import Proofs.Kit.Value.Round.Compare

/-!
# The finite maxima in the attention bound

The score charge is per query row and the V magnitude is per output column.
Both take the maximum over the active keys of the given head and batch.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front

noncomputable section

/-- The row budget of query row `i` at head `h` and batch `b`: the largest scaled score
size `c · size` over the keys (`size` charges each nonzero half at least 2⁻¹⁴, the
MMA's exponent window). The error estimates hold on rows with κ ≤ 2¹⁰. -/
def κ (ℓ : KLaunch) (d : KDecoded) (i h b : Nat) : ℝ :=
  maxOver (seqK ℓ) fun j => scale ℓ * size ℓ d i j h b

/-- The largest |V| in output column `e` over the keys at head `h` and batch `b`:
the bound's M. -/
def maxV (ℓ : KLaunch) (d : KDecoded) (e h b : Nat) : ℝ :=
  maxOver (seqK ℓ) fun j => |inV ℓ d j e h b|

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
    0 < ∑ j ∈ Finset.range (seqK ℓ), weight ℓ d i j h b :=
  Finset.sum_pos (fun _ _ => Real.rpow_pos_of_pos (by norm_num) _)
    ⟨0,Finset.mem_range.mpr hs.keys.1⟩

/-- Uniform magnitudes suffice to check the row budget. Only the charge
uses a floor for subnormals. The real dot product uses the actual entries. -/
theorem κ_le {q k : ℝ} (hn : 0 < seqK ℓ) (hc : 0 ≤ scale ℓ)
    (hq : ∀ e < 128, |inQ ℓ d i e h b| ≤ |q|)
    (hk : ∀ j < seqK ℓ, ∀ e < 128, |inK ℓ d j e h b| ≤ |k|) :
    κ ℓ d i h b ≤ scale ℓ * 128 * max |q| (1/2^14) * max |k| (1/2^14) := by
  obtain ⟨j,hj,hmax⟩ := (maxOver_spec hn fun j => scale ℓ * size ℓ d i j h b).1
  rw [κ,hmax]
  refine (mul_le_mul_of_nonneg_left (charge_sum_le (1/2^14) hq (hk j hj)) hc).trans ?_
  exact le_of_eq (by ring)

/-- With the actual maxima over the query row and key matrix, there are no
auxiliary bounds to supply. -/
theorem κ_le_max (hs : TileShape ℓ d) (hv : Values ℓ d) (i h b : Nat) :
    let q := maxOver 128 fun e => |inQ ℓ d i e h b|
    let k := maxOver (seqK ℓ) fun j => maxOver 128 fun e => |inK ℓ d j e h b|
    κ ℓ d i h b ≤ scale ℓ * 128 * max q (1/2^14) * max k (1/2^14) := by
  intro q k
  have hq (e) (he : e < 128) : |inQ ℓ d i e h b| ≤ q :=
    le_maxOver (f := fun e => |inQ ℓ d i e h b|) he
  have hk (j) (hj : j < seqK ℓ) (e) (he : e < 128) : |inK ℓ d j e h b| ≤ k :=
    (le_maxOver (f := fun e => |inK ℓ d j e h b|) he).trans
      (le_maxOver (f := fun j => maxOver 128 fun e => |inK ℓ d j e h b|) hj)
  have hq' := abs_of_nonneg ((abs_nonneg _).trans (hq 0 (by decide)))
  have hk' := abs_of_nonneg ((abs_nonneg _).trans (hk 0 hs.keys.1 0 (by decide)))
  simpa only [hq',hk'] using κ_le (q := q) (k := k) (i := i) (h := h) (b := b)
    hs.keys.1 (Float.f32_pos hv.scale).2.le (by rwa [hq']) (by rwa [hk'])

end

#print axioms maxOver_spec
#print axioms κ_le
#print axioms κ_le_max

end Lachesis.FA4.Out
