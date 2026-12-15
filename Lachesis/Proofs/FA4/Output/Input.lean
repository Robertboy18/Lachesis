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
  have hm := tile_byte ht (hv.swizzle _ hi' _ hmap) hb hr (by omega : 16*(j%4)+k < 64) hq
  dsimp only at hm
  rw [show 64*(j/4)+(16*(j%4)+k) = 16*j+k by omega] at hm
  let l := 1024+(b.base+16384*(j/4)) + 128*r + 2*(16*(j%4)+k) + q
  let a := l ^^^ l/128%8*16
  have hmem : a ∈ ps.map Prod.snd := List.mem_map_of_mem hm
  obtain ⟨o,ho',ha⟩ := List.mem_map.mp ((ht.footprint hb (by omega)).mem_iff.mp hmem)
  rw [List.mem_range] at ho'
  have hl : (ℓ.env d t.1 t.2).locate (.sp .shared) 1 a = some (shared t.1 (a-1024)) := by
    have hx := locate_shared hd hc (.inl rfl) t.1 t.2 (n := a-1024) (al := 1) (by omega) (by decide) (Nat.mod_one _)
    rwa [Nat.add_sub_of_le (by omega : 1024 ≤ a)] at hx
  refine ⟨a-1024,kmajor_byte t.1 (by omega) b.bounds.2 hj hr hk hq,?_⟩
  have h := hpair hm hl
  rw [hmap,Option.bind_some]
  generalize elemAddr m _ = opt at h ⊢
  cases opt <;> exact h

#print axioms input_byte

end Lachesis.FA4.Out
