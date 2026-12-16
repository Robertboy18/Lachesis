import Proofs.FA4.Output.ChargeWitness
import Proofs.FA4.Output.Sample
import Proofs.FA4.Output.Block.Dot

/-!
# The A/B witnesses through the launch interface

With one key the kernel uses A. With two it uses A and B. The first V row
is one, the second zero. Both examples still meet the whole contract and
`TileInputs`, including all map coordinates outside the selected rows.
-/

namespace Lachesis.FA4.Out.Sample

open Lachesis.Front
open Lachesis.Float (f16 f32)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private def ab (i : Nat) : Nat :=
  if i < 2^21 then 1
  else if i < 2^21 + 128 then kA (i%128)
  else if i < 2^21 + 256 then kB (i%128)
  else if 2^22 ≤ i ∧ i < 2^22 + 128 then 0x3c00
  else 0

private theorem bounded (i : Nat) :
    ab i < 2^16 ∧ (f16.ex false (ab i)).fin ∧ |val f16 (ab i)| ≤ 2^15 := by
  have mem : ab i = 0 ∨ ab i = 1 ∨ ab i = 0x100 ∨ ab i = 0x3c00 := by
    unfold ab kA kB
    split_ifs <;> simp
  have h₀ : f16.ex false 0 = .num false 0 1 (-24) := rfl
  have h₁ : f16.ex false 1 = .num false 1 1 (-24) := rfl
  have h₂ : f16.ex false 0x100 = .num false 256 1 (-24) := rfl
  have h₃ : f16.ex false 0x3c00 = .num false 1024 1 (-10) := rfl
  rcases mem with h|h|h|h <;> rw [h] <;>
    norm_num [val,h₀,h₁,h₂,h₃,Float.Ex.toRat,Float.Ex.fin]

private theorem inputs {d : KDecoded} (hd : decodeKernelText text = .ok d)
    (sk : Nat) {k : Nat} (hk : k < 128) :
    let ℓ := launch 1 sk 0x50000000 ab
    word16 ℓ d 5 [k,0,0,0] = 1 ∧
    word16 ℓ d 6 [k,0,0,0] = kA k ∧ word16 ℓ d 6 [k,1,0,0] = kB k ∧
    word16 ℓ d 7 [k,0,0,0] = 0x3c00 ∧ word16 ℓ d 7 [k,1,0,0] = 0 := by
  let ℓ := launch 1 sk 0x50000000 ab
  have hs : mapAt ℓ d 5 = some (tensor (2^24) 256 2 2 128) ∧
      mapAt ℓ d 6 = some (tensor (2^24+2^22) 128 2 2 128) ∧
      mapAt ℓ d 7 = some (tensor (2^24+2^23) 128 2 2 128) := by
    rw [mapAt_eq hd,mapAt_eq hd,mapAt_eq hd]
    simp only [ℓ,launch]
    decide
  dsimp only
  dsimp only [ℓ] at hs
  simp only [word16,hs.1,hs.2.1,hs.2.2,Option.bind_some]
  simp [elemAddr,tensor,hk,List.zip]
  have h (j n : Nat) (e : n = 2^24 + 2*j) (hj : j < 2^23) :
      initByte ℓ d n + 256 * initByte ℓ d (n+1) = ab j :=
    e.symm ▸ read 1 sk 0x50000000 d hj (bounded j).1
  dsimp only [ℓ] at h
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [h k _ ?_ (by omega), ab, ite_eq_left (by omega)]; omega
  · rw [h (2^21+k) _ ?_ (by omega)]
    · unfold ab
      split_ifs <;> first | omega | rw [show (2^21+k)%128 = k by omega]
    omega
  · rw [h (2^21+128+k) _ ?_ (by omega)]
    · unfold ab
      split_ifs <;> first | omega | rw [show (2^21+128+k)%128 = k by omega]
    omega
  · rw [h (2^22+k) _ ?_ (by omega)]
    · unfold ab
      split_ifs <;> omega
    omega
  · have hz := h (2^22+128+k) (25165824 + (k * 2 + 256)) (by omega) (by omega)
    rw [show ab (2^22+128+k) = 0 by unfold ab; split_ifs <;> omega] at hz
    omega

/-- In particular this applies to both key counts used.
The lower bound is on the actual `size` used by both OBound and LBound. -/
theorem charged {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {sk : Nat} (hk : 1 ≤ sk ∧ sk ≤ 2^20) :
    let ℓ := launch 1 sk 0x50000000 ab
    Contract ℓ d ∧ TileInputs ℓ d ∧ seqK ℓ = sk ∧
    (∀ k < 128, word16 ℓ d 5 [k,0,0,0] = 1 ∧
      word16 ℓ d 6 [k,0,0,0] = kA k ∧ word16 ℓ d 6 [k,1,0,0] = kB k ∧
      word16 ℓ d 7 [k,0,0,0] = 0x3c00 ∧ word16 ℓ d 7 [k,1,0,0] = 0) ∧
    ∀ j < 2, 2^19 ≤ scale ℓ * size f16 0 ℓ d 0 j 0 0 := by
  refine ⟨contract hd (by decide) (by omega) (by decide),
    values hd hk (by decide) finite_inputs.1 bounded, ?_, fun _ h => inputs hd sk h, ?_⟩
  · norm_num [seqK,arg,launch,List.getD]
    omega
  intro j hj
  have hs : arg (launch 1 sk 0x50000000 ab) 9 0 4 = 0x50000000 := by
    norm_num [arg,launch,List.getD]
  rw [scale,hs,size_half]
  have h := inputs hd sk (k := 0) (by decide)
  refine size_floor (fun k => word16 (launch 1 sk 0x50000000 ab) d 5 [k,0,0,0])
    (fun k => word16 (launch 1 sk 0x50000000 ab) d 6 [k,j,0,0]) h.1 ?_
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
  · exact h.2.1
  · exact h.2.2.1

#print axioms charged

end Lachesis.FA4.Out.Sample
