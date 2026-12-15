import Proofs.FA4.Output.Sample

/-! # The first query and its keys in a sample launch

The map sizes are independent of the count used for masking. Only
columns of the 128-wide dot product are required to be present.
-/

namespace Lachesis.FA4.Out.Sample

open Lachesis.Front

set_option maxRecDepth 8192 in
theorem row_zero {d : KDecoded} (hd : decodeKernelText text = .ok d) (sk c : Nat)
    {data : Nat → Nat} (hw : ∀ n, data n < 2^16) (j k : Nat) (h : k < 128) :
    let ℓ := launch 1 sk c data
    word16 ℓ d 5 [k,0,0,0] = data k ∧
    word16 ℓ d 6 [k,j,0,0] = if j < 128 then data (2^21+128*j+k) else 0 := by
  intro ℓ
  have hq : mapAt ℓ d 5 = some (tensor (2^24) 256 2 2 128) := by rw [mapAt_eq hd]; rfl
  have hk : mapAt ℓ d 6 = some (tensor (2^24+2^22) 128 2 2 128) := by rw [mapAt_eq hd]; rfl
  have hread (n a : Nat) (hn : n < 2^23) (ha : a = 2^24 + 2*n) :
      initByte ℓ d a + 256 * initByte ℓ d (a+1) = data n := by
    rw [ha]
    exact read 1 sk c d hn (hw n)
  simp only [word16,hq,hk,Option.bind_some]
  constructor
  · simp [elemAddr,tensor,h,List.zip]
    exact hread k _ (by omega) (by omega)
  · by_cases hj : j < 128
    · simp [elemAddr,tensor,h,hj,List.zip]
      rw [hread (2^21+128*j+k) _ (by omega) (by omega)]
      norm_num
    · simp [elemAddr,tensor,h,hj,List.zip]

#print axioms row_zero

end Lachesis.FA4.Out.Sample
