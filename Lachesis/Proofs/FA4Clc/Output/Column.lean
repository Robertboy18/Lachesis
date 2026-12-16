import Proofs.FA4Clc.Output.Counts
import Proofs.FA4Clc.Output.Conversion
import Proofs.FA4.Output.Block.Dot
import Proofs.FA4.Output.Block.Stream

/-!
# The bf16 column in the causal tile

The first tensor copy uses the signed block index, even when negative.
Then the entire box is clipped and both K and V arrive as zero. No
retained key is in such a tile. This distinction is needed only at the
interface between the copied words and the real-valued specification.
-/

namespace Lachesis.FA4Clc

open Front
open Lachesis.Float (bf16 f32)
open FA4 (arg seqQ)
open FA4.Out (val word16 scale seqK maxOver le_maxOver maxOver_spec charge)
open FA4.Out.Online (Column)

variable {ℓ : KLaunch} {d : KDecoded} {i j e h b w : Nat}

theorem TileShape.positive (hs : TileShape ℓ d) (hi : i < seqQ ℓ) (hj : j < kept ℓ i) :
    0 < keyBlocks ℓ (i/256) := by
  rw [hs.count (show 256*(i/256) < seqQ ℓ by omega)]
  unfold diagonal
  rw [kept_iff] at hj
  omega

def loaded (ℓ : KLaunch) (d : KDecoded) (i a j e h b : Nat) : Nat :=
  if 0 < keyBlocks ℓ (i/256) then word16 ℓ d a [e,j,h,b] else 0

theorem Values.query (hv : Values ℓ d) (xs) :
    Numerics.Operand bf16 (word16 ℓ d 5 xs) :=
  ⟨hv.finite 5 (by simp) _,hv.operands 5 (by simp) _⟩

theorem Values.loaded (hv : Values ℓ d) (i a j e h b : Nat) (ha : a = 6 ∨ a = 7) :
    Numerics.Operand bf16 (FA4Clc.loaded ℓ d i a j e h b) := by
  unfold FA4Clc.loaded
  split
  · rcases ha with rfl|rfl
    · exact ⟨hv.finite 6 (by simp) _,hv.operands 6 (by simp) _⟩
    · exact ⟨hv.finite 7 (by simp) _,(hv.magnitude _).trans (by norm_num)⟩
  exact ⟨rfl,by norm_num [Float.Ex.toRat,show bf16.ex false 0 = .num false 0 1 (-133) from rfl]⟩

theorem Values.nonneg (hv : Values ℓ d) : 0 ≤ κ ℓ d i h b := by
  by_cases hn : 0 < kept ℓ i
  · apply le_trans _ (le_maxOver (show 0 < kept ℓ i from hn))
    exact mul_nonneg (Float.f32_pos hv.scale).2.le ((show (0:ℝ) ≤ 1/2^126 by norm_num).trans (le_max_left ..))
  · simp [κ,maxOver,Nat.eq_zero_of_not_pos hn]

theorem Values.maxV_le (hv : Values ℓ d) :
    maxV ℓ d i e h b ≤ 2^15 := by
  refine max_le (by norm_num) ?_
  rcases Nat.eq_zero_or_pos (kept ℓ i) with h₀|h₀
  · simp [h₀,maxOver]
  obtain ⟨j,_,hj⟩ := (maxOver_spec h₀ (fun j => |input ℓ d 7 j e h b|)).1
  rw [hj]
  exact hv.magnitude _

noncomputable def Values.column (hv : Values ℓ d) (hs : TileShape ℓ d)
    (hi : i < seqQ ℓ) (e : Nat) (hu : κ ℓ d i h b ≤ 2^10) : Column where
  fmt := bf16
  precision := .bfloat
  scale := arg ℓ 9 0 4
  n := kept ℓ i
  B := visits ℓ i
  e := e
  score j := FA4.Out.scale ℓ * FA4Clc.score ℓ d i j h b
  V j := FA4Clc.loaded ℓ d i 7 j e h b
  κ := κ ℓ d i h b
  M := maxV ℓ d i e h b
  width := Nat.mod_lt _ (by decide : 0 < 256^4)
  positive := hv.scale
  count := (hs.visit_bounds hi).2.1
  cover := (hs.visit_bounds hi).2.2.1
  budget := ⟨hv.nonneg,hu⟩
  magnitude := ⟨.inr ⟨le_trans (by norm_num : (1:ℝ)/2^134 ≤ 1/2^104) (le_max_left ..),
    le_max_left ..⟩,hv.maxV_le⟩
  operand j := hv.loaded _ _ _ _ _ _ (.inr rfl)
  bound j hj := by
    simp only [FA4Clc.loaded,ite_eq_left (hs.positive hi hj)]
    exact le_trans (le_maxOver (f:=fun j => |input ℓ d 7 j e h b|) hj) (le_max_right ..)
  format := .inr ⟨rfl,le_max_left _ _⟩
  rounding := bfloat_converted

/-- The eight measured tensor-core operations on the Q and K words. -/
def scoreBits (ℓ : KLaunch) (d : KDecoded) (i j h b : Nat) : Nat → Option Nat :=
  Numerics.chain (Numerics.dot ⟨.tc,bf16,bf16,f32,f32,16,Env.b300⟩ Numerics.blackwell)
    (fun k => word16 ℓ d 5 [k,i,h,b]) (fun k => loaded ℓ d i 6 j k h b) 0

theorem Values.score_finite (hv : Values ℓ d) {r : Nat} (hr : r ≤ 8) :
    ∃ w, scoreBits ℓ d i j h b r = some w ∧
      (f32.ex false w).fin = true ∧ |val f32 w| ≤ (r:ℝ)*2^36 :=
  Numerics.chain_finite (f:=bf16) (by decide) (by omega)
    (fun _ _ => hv.query _) (fun _ _ => hv.loaded _ _ _ _ _ _ (.inl rfl))

theorem Values.scaled_score (hv : Values ℓ d) (hs : TileShape ℓ d)
    (hi : i < seqQ ℓ) (hu : κ ℓ d i h b ≤ 2^10)
    (hw : scoreBits ℓ d i j h b 8 = some w) (hj : j < kept ℓ i) :
    let a := hv.column hs hi e hu
    |a.scaled w| ≤ a.κ ∧ |a.scaled w - a.score j| ≤ 80/2^24*a.κ := by
  let S := fun j => size ℓ d i j h b
  have hκ : FA4.Out.scale ℓ * S j ≤ κ ℓ d i h b :=
    le_maxOver (f:=fun j => FA4.Out.scale ℓ * S j) hj
  have ht := FA4.Out.score_error (f:=bf16) (S:=S j) (floor:=1/2^126)
    (q:=fun k => word16 ℓ d 5 [k,i,h,b]) (k:=fun k => FA4Clc.loaded ℓ d i 6 j k h b)
    (by decide) (.inr (le_trans (by norm_num : (2:ℝ)^(-126:ℤ) ≤ 1/2^126) (le_max_left ..)))
    (by change (2:ℝ)^(-126:ℤ) = _; norm_num)
    (fun _ _ => hv.query _) (fun _ _ => hv.loaded _ _ _ _ _ _ (.inl rfl)) hw
  simp only [FA4Clc.loaded,ite_eq_left (hs.positive hi hj)] at ht
  exact FA4.Out.scale_error (Float.f32_pos hv.scale).2.le hκ (ht (le_max_right ..))

#print axioms Values.score_finite
#print axioms Values.scaled_score

end Lachesis.FA4Clc
