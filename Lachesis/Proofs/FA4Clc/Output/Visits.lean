import Proofs.FA4Clc.Output.Statement
import Proofs.FA4.Flow.KeyRules

/-!
# Per-tile key count

The PTX takes the signed minimum of two rounded-up endpoints. Even
when that minimum is negative the peeled iteration runs once.
-/

namespace Lachesis.FA4Clc

open Front
open FA4 (arg seqQ)
open FA4.Out (seqK)

variable {ℓ : KLaunch} {d : KDecoded} {i j : Nat}

theorem kept_iff : j < kept ℓ i ↔ j < seqK ℓ ∧ j + seqQ ℓ ≤ i + seqK ℓ := by
  unfold kept; omega

/-- The causal end before capping at the key count. It can be negative. -/
def diagonal (ℓ : KLaunch) (q : Nat) : Int :=
  (seqK ℓ : Int) - seqQ ℓ + 256*((q : Int)+1)

theorem TileShape.endpoint (hs : TileShape ℓ d) {q : Nat} (hq : 256*q < seqQ ℓ) :
    -(2^31) + 256 ≤ diagonal ℓ q ∧ diagonal ℓ q < 2^31 := by
  have := hs.keys; have := hs.signed
  unfold diagonal; omega

theorem TileShape.count (hs : TileShape ℓ d) {q : Nat} (hq : 256*q < seqQ ℓ) :
    keyBlocks ℓ q = min (((seqK ℓ : Int)+127)/128) ((diagonal ℓ q+127)/128) := by
  have hk := toInt_small (show seqK ℓ < 2^31 by have := hs.keys; omega)
  change min ((toInt 32 (seqK ℓ)+127)/128) ((toInt 32 (ofInt 32 (diagonal ℓ q))+127)/128) = _
  rw [hk,FA4.Cut.signed_word (by have := hs.endpoint hq; omega)]

theorem TileShape.visit_bounds (hs : TileShape ℓ d) (hi : i < seqQ ℓ) :
    1 ≤ visits ℓ i ∧ visits ℓ i ≤ 8192 ∧ kept ℓ i ≤ 128*visits ℓ i ∧
    (1 < visits ℓ i → 128*(visits ℓ i-1) < seqK ℓ ∧
      128*(visits ℓ i-1) < diagonal ℓ (i/256)) := by
  have hq : 256*(i/256) < seqQ ℓ := by omega
  unfold visits kept
  rw [hs.count hq]
  unfold diagonal
  have := hs.keys
  omega

end Lachesis.FA4Clc
