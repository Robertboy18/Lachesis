import Proofs.FA4.Matrix.Operands
import Proofs.FA4.Addresses
import Proofs.Kit.Matrix.Operands

/-!
# Shared operands of FA4's multiplies

Check the finite descriptor set with `Desc.of` and `Desc.address`. All the symbolically many passes use these same descriptors, copied into the dynamic array of their CTA.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {g s j v base c t : Nat} {tr : Bool}

def inTile (v : Nat) (tr : Bool) (base : Nat) : Bool :=
  (Desc.of v).any fun dc => (dc.offsets .f16 tr 128).all fun n =>
    1024 + base ≤ n && n < 1024 + base + 32768

theorem q_in_tile (hg : g < 2) (hj : j < 8) : inTile (kMajor (qBase g) j) false (qBase g) := by
  have h : ∀ (g : Fin 2) (j : Fin 8), inTile (kMajor (qBase g) j) false (qBase g) := by native_decide
  exact h ⟨_,hg⟩ ⟨_,hj⟩

theorem k_in_tile (hs : s < 3) (hj : j < 8) : inTile (kMajor (kvBase s) j) false (kvBase s) := by
  have h : ∀ (s : Fin 3) (j : Fin 8), inTile (kMajor (kvBase s) j) false (kvBase s) := by native_decide
  exact h ⟨_,hs⟩ ⟨_,hj⟩

theorem v_in_tile (hs : s < 3) (hj : j < 8) : inTile (nMajor (kvBase s) j) true (kvBase s) := by
  have h : ∀ (s : Fin 3) (j : Fin 8), inTile (nMajor (kvBase s) j) true (kvBase s) := by native_decide
  exact h ⟨_,hs⟩ ⟨_,hj⟩

def tileBytes (c v : Nat) (tr : Bool) : List Loc :=
  ((Desc.of v).toList.flatMap fun dc => dc.offsets .f16 tr 128).map fun a => shared c (a-1024)

theorem inTile.placed (hv : inTile v tr base) :
    ∃ dc, Desc.of v = some dc ∧ ∀ n ∈ dc.offsets .f16 tr 128, 1024 + base ≤ n ∧ n < 1024 + base + 32768 := by
  cases h : Desc.of v with
  | none => simp [inTile, h] at hv
  | some dc =>
    refine ⟨dc,rfl,?_⟩
    simpa [inTile, h, List.all_eq_true] using hv

theorem inTile.mem (hv : inTile v tr base) {l : Loc} (hl : l ∈ tileBytes c v tr) :
    ∃ n, base ≤ n ∧ n < base+32768 ∧ l = shared c n := by
  obtain ⟨dc,hd,he⟩ := inTile.placed hv
  simp only [tileBytes, hd, Option.toList_some, List.flatMap_singleton, List.mem_map] at hl
  obtain ⟨n,hn,rfl⟩ := hl
  have := he n hn
  exact ⟨n-1024,by omega,by omega,rfl⟩

theorem inTile.operand (hv : inTile v tr base)
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (ht : base + 32768 ≤ 232448) (c t : Nat) :
    shared_operand (ℓ.env d c t) .f16 v tr 128 (tileBytes c v tr) := by
  obtain ⟨dc,hdc,he⟩ := inTile.placed hv
  refine ⟨dc,hdc,?_⟩
  simp only [tileBytes, hdc, Option.toList_some, List.flatMap_singleton]
  apply mapM_some
  intro n hn
  have := he n hn
  have e := locate_shared hd hc (.inl rfl) c t (n := n-1024) (al := 1) (by omega) (by decide) (Nat.mod_one _)
  rwa [Nat.add_sub_of_le (by omega : 1024 ≤ n)] at e

end Lachesis.FA4.Matrix
