import Proofs.FA4Clc.Contract
import Proofs.FA4.Shape

/-!
# Exact causal attention and the words to compare with it

The mask is right aligned. K:fa4-clc-causal:2008–2018 subtracts the
first key of the block from the key count and caps that remainder at
the row's inclusive diagonal. K:3543–3551 uses the diagonal alone on
a lower block. All coordinates below are zero based.
-/

namespace Lachesis.FA4Clc

open Front
open Lachesis.Float (bf16 f32)
open FA4 (seqQ arg lseAt Thread)
open FA4.Out (seqK scale word16 val maxOver mean logError oBytes)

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

/-- The initial bf16 tensor element. Tensor maps 5, 6 and 7 are Q, K and V. -/
noncomputable def input (ℓ : KLaunch) (d : KDecoded) (a i k h b : Nat) : ℝ :=
  val bf16 (word16 ℓ d a [k,i,h,b])

/-- A positive finite multiplier and finite operands. The unscaled QK
accumulation takes place in single precision before multiplication by the
scale. Finite bf16 inputs alone can overflow it. -/
structure Values (ℓ : KLaunch) (d : KDecoded) : Prop where
  scale : (f32.ex false (arg ℓ 9 0 4)).pos = true
  finite : ∀ a ∈ [5,6,7], ∀ xs, (bf16.ex false (word16 ℓ d a xs)).fin = true
  operands : ∀ a ∈ [5,6], ∀ xs, |val bf16 (word16 ℓ d a xs)| ≤ 2^16
  magnitude : ∀ xs, |val bf16 (word16 ℓ d 7 xs)| ≤ 2^15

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

/-- Unscaled, before the measured MMA and the f32 epilogue are accounted for. -/
def score (ℓ : KLaunch) (d : KDecoded) (i j h b : Nat) : ℝ :=
  ∑ k ∈ Finset.range 128, input ℓ d 5 i k h b * input ℓ d 6 j k h b

/-- Base two, with the decoded single-precision multiplier in parameter 9. -/
def weight (ℓ : KLaunch) (d : KDecoded) (i h b j : Nat) : ℝ :=
  (2 : ℝ) ^ (scale ℓ * score ℓ d i j h b)

/-- Nonzero subnormals use their raw leading place in D15. A floor
on the whole dot pays for alignment and f32 underflow at tiny scores. -/
def size (ℓ : KLaunch) (d : KDecoded) (i j h b : Nat) : ℝ :=
  let cost (x : ℝ) := FA4.Out.charge x (1/2^126)
  max (1/2^126) (∑ k ∈ Finset.range 128,
    cost (input ℓ d 5 i k h b) * cost (input ℓ d 6 j k h b))

/-- Largest scaled charge among the retained keys. -/
def κ (ℓ : KLaunch) (d : KDecoded) (i h b : Nat) : ℝ :=
  maxOver (kept ℓ i) fun j => scale ℓ * size ℓ d i j h b

/-- Column maximum on this prefix with a floor for accumulation underflow. -/
def maxV (ℓ : KLaunch) (d : KDecoded) (i e h b : Nat) : ℝ :=
  max (1/2^104) (maxOver (kept ℓ i) fun j => |input ℓ d 7 j e h b|)

/-- Error in a bf16 output element. B counts tile visits, A is the weighted
mean of magnitudes and M bounds the column on the retained prefix.
The bound is (9·2⁻¹⁰ + (B + κ)·2⁻¹⁷)·A + 5B·2⁻²³·M + 2⁻¹³⁴.
The two packed conversions each use unit roundoff 2⁻⁸. The floor on
M absorbs D15 alignment when bf16 values have tiny raw exponents. -/
def errorO (B κ A M : ℝ) : ℝ :=
  FA4.Out.Precision.bfloat.error B κ A M

/-- In a nonempty row compare with a weighted mean and the natural log of
the weight sum. The empty case specifies the kernel's sentinel pair. -/
def estimate (ℓ : KLaunch) (d : KDecoded) (i e h b o l : Nat) : Prop :=
  let n := kept ℓ i
  let B := visits ℓ i
  let w := weight ℓ d i h b
  let v := fun j => input ℓ d 7 j e h b
  let L := Real.log (∑ j ∈ Finset.range n, w j)
  let K := κ ℓ d i h b
  let M := maxV ℓ d i e h b
  if n = 0 then (bf16.ex false o).fin ∧ val bf16 o = 0 ∧ l = 0xff800000
  else K ≤ 2^10 →
    (bf16.ex false o).fin ∧ (f32.ex false l).fin ∧
    |val bf16 o - mean n w v| ≤ errorO B K (mean n w (fun j => |v j|)) M ∧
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
