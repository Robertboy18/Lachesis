import Proofs.Kit.Kit
import Mathlib.Data.List.Nodup

/-! # Matching a byte across a clipped store

The shared and global footprints of a tensor store skip the same
out-of-bounds samples. A destination byte has a unique index when the
in-bounds addresses are distinct and the lookup is injective there.
-/

namespace Lachesis

open Front

variable {ps : List (Option Nat × Nat)} {g a : Nat}

private theorem store_index (h : (some g,a) ∈ ps) :
    ∃ i : Nat, (ps.filterMap Prod.fst)[i]? = some g ∧
      (ps.filterMap fun p => p.1.map fun _ => p.2)[i]? = some a := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0,by simp⟩
    obtain ⟨i,hg,ha⟩ := ih h
    rcases p with ⟨_|_,_⟩
    · exact ⟨i,by simp [hg,ha]⟩
    · exact ⟨i+1,by simp [hg,ha]⟩

theorem store_byte {L : Type} {s d : Nat → Option L} {src dst : List L} {x y : L}
    (hs : (ps.filterMap fun p => p.1.map fun _ => p.2).mapM s = some src)
    (hd : (ps.filterMap Prod.fst).mapM d = some dst)
    (nd : (ps.filterMap Prod.fst).Nodup)
    (hp : (some g,a) ∈ ps) (hx : s a = some x) (hy : d g = some y)
    (inj : ∀ g', d g' = some y → g' = g) :
    ∃ i : Nat, src[i]? = some x ∧ dst[i]? = some y ∧ ∀ j : Nat, dst[j]? = some y → i = j := by
  obtain ⟨i,hg,ha⟩ := store_index hp
  refine ⟨i,by rw [← (mapM_getElem? hs).2,ha]; exact hx,
    by rw [← (mapM_getElem? hd).2,hg]; exact hy,?_⟩
  intro j hj
  obtain ⟨g',hg',hl⟩ := Option.bind_eq_some_iff.mp (((mapM_getElem? hd).2 j).trans hj)
  exact nd.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp hg).1
    (hg.trans (by rw [hg',inj g' hl]))

#print axioms store_byte

end Lachesis
