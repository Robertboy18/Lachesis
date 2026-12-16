import Proofs.FA4Clc.Contract
import Proofs.FA4.Shape

/-!
# Exact causal attention and the words to compare with it

The reference, its row budget and the input premises are FA4's (`../../FA4/Output/Statement.lean`) read in `.bf16`
over each row's retained keys `kept`. The mask is right aligned. K:fa4-clc-causal:2008–2018 subtracts the
first key of the block from the key count and caps that remainder at
the row's inclusive diagonal. K:3543–3551 uses the diagonal alone on
a lower block. All coordinates below are zero based.
-/

namespace Lachesis.FA4Clc

open Front
open Lachesis.Float (bf16 f32)
open FA4 (seqQ arg lseAt Thread)
open FA4.Out (seqK val κ maxV attnO meanAbsV attnL Precision logError oBytes)

/-- Layout and arithmetic conditions for a scheduled row. Safety
alone permits clipped tensors, other swizzles and arbitrary lengths. -/
structure TileShape (ℓ : KLaunch) (d : KDecoded) : Prop extends FA4.Out.Mapped ℓ d (heads ℓ) (batches ℓ) where
  /-- Signed LSE guard at K:7523–7541. -/
  signed : seqQ ℓ < 2^31
  /-- Room even for the fourth group's shift distance at the first row. -/
  distance : seqQ ℓ + 128 ≤ seqK ℓ + 2^31
  /-- At most 8192 blocks. A tile always executes the peeled iteration. -/
  keys : seqK ℓ ≤ 2^20

/-- A full grid with enough query blocks covers every logical row.
The estimate for an individual scheduled tile needs neither condition. -/
structure Shape (ℓ : KLaunch) (d : KDecoded) : Prop extends TileShape ℓ d where
  grid : ℓ.grid.1 = blocks ℓ ∧ ℓ.grid.2.1 = heads ℓ
  queryBlocks : seqQ ℓ ≤ 256 * blocks ℓ

/-- Keys j with j < seqK and j + seqQ ≤ i + seqK. Natural subtraction
makes the prefix empty above the first diagonal when queries outnumber keys. -/
def kept (ℓ : KLaunch) (i : Nat) : Nat :=
  min (seqK ℓ) (i + seqK ℓ + 1 - seqQ ℓ)

/-- K:fa4-clc-causal:473–509. Both ceilings use signed 32-bit words.
The kernel peels a first iteration even when the count is nonpositive. -/
def keyBlocks (ℓ : KLaunch) (m : Nat) : Int :=
  let stop := ofInt 32 ((arg ℓ 1 0 4 : Int) - FA4.seqQ ℓ + 256 * (m + 1))
  min (FA4.keyBlocks ℓ) ((toInt 32 stop + 127) / 128)

/-- Visits of the row's 256-query tile, including a mandatory first visit
even for a nonpositive signed count (K:492–510). -/
def visits (ℓ : KLaunch) (i : Nat) : Nat :=
  max 1 (keyBlocks ℓ (i / 256)).toNat

noncomputable section

/-- In a nonempty row compare the bf16 output with exact attention over the row's retained keys and the f32 LSE with
their log-sum-exp (`FA4.Out.attnO`, `FA4.Out.attnL`); the empty case specifies the kernel's sentinel pair. B counts tile
visits; the row budget κ floors each score's size at 2⁻¹²⁶, `.f32`'s smallest normal (`FA4.Out.size`); A is the
weighted mean of magnitudes and M the column's largest magnitude on the prefix, floored at 2⁻¹⁰⁴ to absorb D15
alignment when bf16 values have tiny raw exponents. The O bound is (9·2⁻¹⁰ + (B + κ)·2⁻¹⁷)·A + 5B·2⁻²³·M + 2⁻¹³⁴:
the two packed conversions each use unit roundoff 2⁻⁸. -/
def estimate (ℓ : KLaunch) (d : KDecoded) (i e h b o l : Nat) : Prop :=
  let n := kept ℓ i
  let B := visits ℓ i
  let K := κ bf16 (1/2^126) ℓ d n i h b
  let M := max (1/2^104) (maxV bf16 ℓ d n e h b)
  let L := attnL bf16 ℓ d n i h b
  if n = 0 then (bf16.ex false o).fin ∧ val bf16 o = 0 ∧ l = 0xff800000
  else K ≤ 2^10 →
    (bf16.ex false o).fin ∧ (f32.ex false l).fin ∧
    |val bf16 o - attnO bf16 ℓ d n i e h b| ≤ Precision.bfloat.error B K (meanAbsV bf16 ℓ d n i e h b) M ∧
    |val f32 l - L| ≤ logError B K + |L|/2^22

/-- Both outputs have all their bytes and a unique coherence-last word. -/
def WithinAt (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (i e h b : Nat) : Prop :=
  ∃ os ls, oBytes ℓ d i e h b = some os ∧ bytesAt ℓ (lseAt ℓ i h b) 4 = some ls ∧
    ∃ o < 2^16, ∃ l < 2^32, (∀ w, Ends X os w ↔ w = o) ∧ (∀ w, Ends X ls w ↔ w = l) ∧
      estimate ℓ d i e h b o l

/-- Every output column of every row, head and batch. -/
def Within (ℓ : KLaunch) (d : KDecoded) {E : Type} (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop :=
  ∀ i < seqQ ℓ, ∀ e < 128, ∀ h < heads ℓ, ∀ b < batches ℓ, WithinAt ℓ d X i e h b

end
end Lachesis.FA4Clc
