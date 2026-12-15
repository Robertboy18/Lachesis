import Proofs.FA4.Output.InputLayout
import Proofs.FA4.Staging.Vector
import Proofs.Kit.Realizable.Front.LayoutTile
import Proofs.Kit.Value.Ship

/-! # Matching correction vectors to a tensor store

A row has eight 16-byte vectors in each 64-column box. The shared address
uses the same three-bit XOR as the tensor map, leaving the word and
half-word indices within the vector intact.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {g e q : Nat}

private theorem vector_byte (t g e : Nat) (hq : q < 2) :
    let x := 1024 + (oBase g + 16384*(e/64)) + 128*(t%128) + 2*(e%64) + q
    x ^^^ x/128%8*16 = 1024 + (vectorBase t g (e/8) + (e%8/2)*4 + (2*(e%2)+q)) := by
  let x := 1024 + (oBase g + 16384*(e/64)) + 128*(t%128) + 2*(e%64) + q
  let y := x/128%8*16
  have hhi : (x ^^^ y)/128 = x/128 := by
    change (x ^^^ y)/2^7 = _
    rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt (by unfold y; omega : y < 2^7),Nat.xor_zero]
  have hlo : (x ^^^ y)%16 = x%16 := by
    change (x ^^^ y)%2^4 = _
    rw [Nat.xor_mod_two_pow,show y%2^4 = 0 by unfold y; omega,Nat.xor_zero]
  have hmid : (x ^^^ y)/16%8 = t%8 ^^^ (e/8%8) := by
    change (x ^^^ y)/2^4%2^3 = _
    rw [Nat.xor_div_two_pow,Nat.xor_mod_two_pow,Nat.xor_comm]
    congr 1 <;> simp only [y,x,oBase] <;> omega
  have hrow : (x ^^^ y)/16/8 = 32 + 256*g + 128*(e/64) + t%128 := by
    rw [Nat.div_div_eq_div_mul,show 16*8=128 from rfl,hhi]
    unfold x oBase
    omega
  rw [show x%16 = 4*(e%8/2) + 2*(e%2) + q by unfold x oBase; omega] at hlo
  change x ^^^ y = _
  unfold vectorBase oBase
  rw [Nat.div_div_eq_div_mul,show 8*8=64 from rfl]
  omega

/-- Both bytes of a correction lane's selected half survive clipping
whenever its tensor-map coordinate is in bounds. -/
theorem output_byte (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hv : TileShape ℓ d)
    {t c s i a : Nat} {m : Tmap} {ps : List (Option Nat × Nat)}
    {src dst : List Loc} {l : Loc}
    (hg : g < 2) (he : e < 128) (hq : q < 2) (hm : mapAt ℓ d 8 = some m)
    (hb : m.bytes (oCoords ℓ i g (e/64)) (1024 + (oBase g + 16384*(e/64))) = some ps)
    (hs : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM
        ((ℓ.env d c s).locate (.sp .shared) 1) = some src)
    (hdst : (ps.filterMap Prod.fst).mapM (ℓ.allocLoc 1) = some dst)
    (ha : elemAddr m [e,256*query ℓ i + 128*g + t%128,head ℓ i,batch ℓ i] = some a)
    (hl : ℓ.allocLoc 1 (a+q) = some l) :
    ∃ p : Nat, src[p]? = some (shared c (vectorBase t g (e/8) + (e%8/2)*4 + (2*(e%2)+q))) ∧
      dst[p]? = some l ∧ ∀ j : Nat, dst[j]? = some l → p = j := by
  have ht := hc.tile_at (by simp : 8 ∈ [5,6,7,8]) hm
  have hxy := tile_byte ht (hv.swizzle 8 (by simp) m hm) hb (by omega : t%128 < 128)
    (by omega : e%64 < 64) hq
  dsimp only at hxy
  rw [show 64*(e/64)+e%64 = e by omega,ha,Option.map_some,vector_byte t g e hq] at hxy
  have hstride : ∀ a, m.axes.head? = some a → a.stride ≤ 16 := by
    obtain ⟨_,_,_,_,haxes,hst,-⟩ := ht.axes
    simp [haxes,hst]
  refine store_byte hs hdst (Realizable.Layout.tile hstride hb).2 hxy ?_ hl
    (fun _ hx => allocLoc_inj hx hl)
  apply locate_shared hd hc (.inl rfl) _ _ _ (by decide) (Nat.mod_one _)
  have := (vectorBase.bounds t (by omega : e/8 < 16) g).2.1
  unfold oBase at this
  omega

#print axioms output_byte

end Lachesis.FA4.Out
