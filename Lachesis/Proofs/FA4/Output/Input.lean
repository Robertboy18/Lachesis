import Proofs.FA4.Output.InputCoords
import Proofs.FA4.Output.InputLayout

/-! # The source of each shared operand byte

A `k`-major MMA instruction reads 16 half-precision elements of a row, so four consecutive instructions address a 64-element tensor box. The map's clipping decision determines whether the shared byte is written by the copy or by the zero fill in the same record.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix
open Staging (Batch Source)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {t : Thread ℓ} {b : Batch ℓ}
  {src dst fill : List Loc} {v w : Val} {n j r k q : Nat}

theorem input_byte (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hv : TileShape ℓ d)
    (H : Cut.View loadCheck d f)
    (hj : j < 8) (hr : r < 128) (hk : k < 16) (hq : q < 2)
    (ho : Staging.Occurs ℓ t (f.wins t) (b.load (j/4)) (.load b.src (j/4)))
    (he : (runs t)[n]? = some (tileRec src dst (mbFp t.1 b.full) fill 16384 v w))
    (hp : f.pos t n = b.load (j/4)) :
    ∃ sh, (tileBytes t.1 (kMajor b.base j) false)[32*r+2*k+q]? = some (shared t.1 sh) ∧
      match (mapAt ℓ d b.src.idx).bind (elemAddr · [16*j+k,inputRow b t.1+r,
        head ℓ (work ℓ t.1 b.i),batch ℓ (work ℓ t.1 b.i)]) with
      | some a => ∃ p : Nat, dst[p]? = some (shared t.1 sh) ∧ ∃ l, src[p]? = some l ∧ ℓ.allocLoc 1 (a+q) = some l
      | none => shared t.1 sh ∈ fill := by
  obtain ⟨m,ps,hmap,hb,hpair⟩ := input_pairs hd hc hv H ho he hp
  obtain ⟨hi,_,hal,hbound,_,_⟩ := Source.bounds b.valid b.i (by omega : j/4 < 2)
  change (b.base+16384*(j/4))%128 = 0 at hal
  change b.base+16384*(j/4)+16384 ≤ 232448 at hbound
  have hi' := List.mem_append_left [8] hi
  have ht := hc.tile_at hi' hmap
  simpa only [address,← Int.natCast_add,Int.natCast_nonneg,ite_true,Int.toNat_natCast] using!
    box_byte (t:=t) (src:=src) (dst:=dst) (fill:=fill) ht (hv.swizzle _ hi' _ hmap) hmap hb
      hpair hal b.bounds.2 (fun n hn => locate_shared hd hc (.inl rfl) _ _ hn (by decide)
        (Nat.mod_one _)) hj hr hk hq

#print axioms input_byte

end Lachesis.FA4.Out
