import Proofs.FA4.Output.GuardWitness
import Proofs.FA4.Output.ChargeLaunch
import Proofs.FA4.Output.RangeWitness
import Proofs.FA4.Output.ScoreError

/-!
# Domain checks for the error claim

The signed query check excludes the skipped store. The other witnesses
are about the numeric conclusions, which require a qualifying κ even
for finiteness. Neither exclusion changes the set of inputs in TileInputs.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16 f32)

theorem Sample.skipped_outside : ¬seqQ skipped < 2^31 := by decide

/-- The actual A and B launches fail the size test already at key zero.
`charged` allows both counts, and even larger counts using the same maps. -/
theorem Sample.keys_outside {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {sk : Nat} (hk : 1 ≤ sk ∧ sk ≤ 2^20) :
    ∃ ℓ, Contract ℓ d ∧ TileInputs ℓ d ∧ seqQ ℓ < 2^31 ∧ seqK ℓ = sk ∧
      (∀ k < 128, word16 ℓ d 5 [k,0,0,0] = 1 ∧
        word16 ℓ d 6 [k,0,0,0] = kA k ∧ word16 ℓ d 6 [k,1,0,0] = kB k) ∧
      ¬∃ κ : ℝ, κ ≤ 2 ^ 10 ∧ ∀ j < seqK ℓ, scale ℓ * size f16 0 ℓ d 0 j 0 0 ≤ κ := by
  obtain ⟨hc,hv,hs,hw,h⟩ := charged hd hk
  refine ⟨_,hc,hv,by norm_num [seqQ,launch,arg,List.getD],hs,fun k h' => ⟨(hw k h').1,(hw k h').2.1,(hw k h').2.2.1⟩,?_⟩
  rintro ⟨κ,hκ,hk'⟩
  exact (by norm_num : ¬(2:ℝ)^19 ≤ 2^10) ((h 0 (by decide)).trans ((hk' 0 hv.keys.1).trans hκ))

/-- Already the first product of `range_witness` exceeds the budget
on the only key, even though its positive scale is finite. -/
theorem range_outside {ℓ : KLaunch} {d : KDecoded} {r a b : Nat}
    (hc : arg ℓ 9 0 4 = 0x7f000000)
    (hq : word16 ℓ d 5 [0,r,a,b] = 0x2400)
    (hk : word16 ℓ d 6 [0,0,a,b] = 0x3c00) :
    ¬∃ κ : ℝ, κ ≤ 2 ^ 10 ∧ scale ℓ * size f16 0 ℓ d r 0 a b ≤ κ := by
  obtain ⟨h₁,h₂,h₃⟩ := range_witness.2.2.2.1
  rintro ⟨κ,hκ,h⟩
  have hp : charge (input f16 ℓ d 5 r 0 a b) (1/2^14) * charge (input f16 ℓ d 6 0 0 a b) (1/2^14) ≤
      size f16 0 ℓ d r 0 a b := by
    rw [size_half]
    exact Finset.single_le_sum
      (f := fun k => charge (input f16 ℓ d 5 r k a b) (1/2^14) * charge (input f16 ℓ d 6 0 k a b) (1/2^14))
      (fun _ _ => mul_nonneg (charge_nonneg _) (charge_nonneg _))
      (Finset.mem_range.mpr (by decide : 0 < 128))
  rw [scale,hc,h₃] at h
  have := (mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ 2^127)).trans (h.trans hκ)
  norm_num [input,hq,hk,h₁,h₂,charge,max_def] at this

#print axioms Sample.skipped_outside
#print axioms Sample.keys_outside
#print axioms range_outside

end Lachesis.FA4.Out
