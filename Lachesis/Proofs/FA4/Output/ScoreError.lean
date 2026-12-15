import Proofs.FA4.Output.Product
import Proofs.Kit.Value.ChainError

/-! # The charged score bound

The total charge pays for every prefix of the absolute product sum and
for each active product's raw place. Thus the eight D15 windows cost at
most 80 single-precision units of roundoff times the one score size.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16 f32)
open Finset (range)

theorem abs_le_charge (x : ℝ) : |x| ≤ charge x := by
  unfold charge
  split
  next h => simp [h]
  exact le_max_left ..

theorem charge_nonneg (x : ℝ) : 0 ≤ charge x := (abs_nonneg _).trans (abs_le_charge x)

variable {ℓ : KLaunch} {d : KDecoded} {c row col w : Nat} {b : Matrix.Block ℓ c}

private theorem abs_products (ℓ : KLaunch) (d : KDecoded) (i j h a : Nat) :
    ∑ k ∈ range 128, |inQ ℓ d i k h a * inK ℓ d j k h a| ≤ size ℓ d i j h a := by
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_mul (abs_le_charge _) (abs_le_charge _) (abs_nonneg _) (charge_nonneg _)

theorem abs_score (ℓ : KLaunch) (d : KDecoded) (i j h a : Nat) :
    |score ℓ d i j h a| ≤ size ℓ d i j h a :=
  (Finset.abs_sum_le_sum_abs ..).trans (abs_products ℓ d i j h a)

/-- S1 for the actual score word of any key block and query lane. -/
theorem Values.score_error (hv : Values ℓ d) (hw : scoreBits d b row col 8 = some w) :
    let tile := work ℓ c b.tile
    let i := 256 * query ℓ tile + 128 * b.g + row
    let j := 128 * (FA4.keys ℓ - 1 - b.z) + col
    let A := size ℓ d i j (head ℓ tile) (batch ℓ tile)
    |val f32 w| ≤ A ∧
    |val f32 w - score ℓ d i j (head ℓ tile) (batch ℓ tile)| ≤ 80/2^24 * A := by
  intro tile i j A
  let Q := fun k => inQ ℓ d i k (head ℓ tile) (batch ℓ tile)
  let K := fun k => inK ℓ d j k (head ℓ tile) (batch ℓ tile)
  have hzero : val f32 0 = 0 := abs_nonpos_iff.mp (by simpa [val] using Numerics.dot_zero.2)
  have hs : |val f32 0| + ∑ k ∈ range (16*8), |Q k * K k| ≤ A := by
    rw [hzero,abs_zero,zero_add]
    exact abs_products ℓ d i j (head ℓ tile) (batch ℓ tile)
  have hp (k : Nat) (hk : k < 16*8) (hq : Q k ≠ 0) (hK : K k ≠ 0) :
      max |Q k| (1/2^14) * max |K k| (1/2^14) ≤ A + 0 + 0 := by
    have hm : charge (Q k) * charge (K k) ≤ A :=
      Finset.single_le_sum (f:=fun u => charge (Q u) * charge (K u))
        (fun _ _ => mul_nonneg (charge_nonneg _) (charge_nonneg _)) (Finset.mem_range.mpr hk)
    simpa [charge,hq,hK] using hm
  obtain ⟨r,hr,_,_,hm,he⟩ := Numerics.chain_error (U:=fun _ => 0) (R:=0) (j:=8) (c:=0)
    (a:=inputWord (ℓ:=ℓ) d ⟨b.tile,0,.q b.g,b.hg,rfl⟩ c row)
    (b:=inputWord (ℓ:=ℓ) d ⟨b.tile,b.z,.kv false,b.hz⟩ c col)
    (fun _ _ => hv.finite 5 (by simp) _) (fun _ _ => hv.finite 6 (by simp) _)
    ⟨Numerics.dot_zero.1,by change |val f32 0| ≤ _; rw [hzero,abs_zero]; positivity⟩
    (by decide) hs le_rfl (fun _ _ => le_rfl) hp
  have : r = w := Option.some.inj (hr.symm.trans hw)
  subst r
  refine ⟨hm.trans hs,?_⟩
  change |val f32 w - (val f32 0 + score ℓ d i j (head ℓ tile) (batch ℓ tile))| ≤ _ at he
  simpa only [hzero,zero_add,Finset.sum_const_zero,mul_zero,add_zero,Nat.cast_ofNat,
    show (10:ℝ)*8 = 80 by norm_num] using he

#print axioms abs_score
#print axioms Values.score_error

end Lachesis.FA4.Out
