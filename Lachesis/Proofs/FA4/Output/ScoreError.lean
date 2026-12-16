import Proofs.FA4.Output.Block.Dot
import Proofs.FA4.Output.Product

/-! # The charged error of each score word in FA4 -/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (Fmt f16 f32)
open Finset (range)

variable {ℓ : KLaunch} {d : KDecoded} {c row col w : Nat} {b : Matrix.Block ℓ c}

/-- S1 for the actual score word of any key block and query lane. -/
theorem Values.score_error (hv : Values ℓ d) (hw : scoreBits d b row col 8 = some w) :
    let tile := work ℓ c b.tile
    let i := 256 * query ℓ tile + 128 * b.g + row
    let j := 128 * (FA4.keys ℓ - 1 - b.z) + col
    let A := size ℓ d i j (head ℓ tile) (batch ℓ tile)
    |val f32 w| ≤ A ∧
    |val f32 w - score ℓ d i j (head ℓ tile) (batch ℓ tile)| ≤ 80/2^24 * A := by
  intro tile i j A
  exact Out.score_error (f:=f16) (S:=A) (floor:=1/2^14)
    (q:=inputWord (ℓ:=ℓ) d ⟨b.tile,0,.q b.g,b.hg,rfl⟩ c row)
    (k:=inputWord (ℓ:=ℓ) d ⟨b.tile,b.z,.kv false,b.hz⟩ c col)
    (by decide) (.inl rfl) (by change (2:ℝ)^(-14:ℤ) = _; norm_num)
    (fun _ _ => .half (hv.finite 5 (by simp) _)) (fun _ _ => .half (hv.finite 6 (by simp) _))
    hw le_rfl

#print axioms Values.score_error

end Lachesis.FA4.Out
