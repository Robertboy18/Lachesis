import Proofs.Kit.Value.Final
import Proofs.Kit.Kit
import Proofs.Kit.Host

/-!
# Observing bytes from a proper part of one numeric write

Each slice fixes one byte of the result, and the result fits its own
footprint's width (`Exec.Returns`'s number bound), so the slices fix it.
-/

namespace Lachesis

open Front

theorem bytesAt.heap (h : bytesAt ℓ a k = some ls) (hl : l ∈ ls) :
    ∃ i j, l = .heap i j := by
  obtain ⟨_,_,h⟩ := mapM_mem h l hl
  obtain ⟨i,_,_,_,rfl⟩ := KLaunch.allocLoc_heap h
  exact ⟨i,_,rfl⟩

theorem bytesAt.distinct (h : bytesAt ℓ a k = some ls) : ls.Nodup := by
  have he := mapM_getElem? h
  have len := he.1.trans List.length_range
  have atIndex (i) (hi : i < ls.length) : ℓ.allocLoc 1 (a+i) = some ls[i] := by
    have h' := he.2 i
    rw [List.getElem?_range (by omega : i < k),List.getElem?_eq_getElem hi] at h'
    exact h'
  apply List.nodup_iff_injective_get.mpr
  intro i j hij
  have hx := atIndex i i.isLt
  change ℓ.allocLoc 1 (a+i.val) = some (ls.get i) at hx
  rw [hij] at hx
  exact Fin.ext (Nat.add_left_cancel (allocLoc_inj hx (atIndex j j.isLt)))

end Lachesis

namespace Lachesis.Exec

variable {I : Ids} {E : Type} {G : Exec I E}
  {src : E → I.Loc → Prop} {ls : List I.Loc} {w : E} {n y k : Nat}

theorem returns_slice (hs : ∀ x l, src x l ↔ x = w ∧ l ∈ ls)
    (hw : G.wv w = .num n) (hyb : y < 2 ^ (8 * ls.length))
    (h8 : ∀ l ∈ ls, (G.space l).bits = 8)
    (parts : ∀ (i : Nat) l, ls[i]? = some l → (∃ p : Nat, (G.fp w)[p]? = some l) ∧
      ∀ p : Nat, (G.fp w)[p]? = some l → (Val.num n).part 8 p = (Val.num y).part 8 i) :
    G.Returns src ls (.num y) ∧ ∀ x, G.Returns src ls (.num x) → x = y := by
  have nonobj : ∀ e l, src e l → (G.wv e).obj = false := by
    intro e l h
    rw [(hs _ _).mp h |>.1,hw]; rfl
  constructor
  · refine ⟨fun ⟨e,l,h,ho⟩ => (Bool.false_ne_true ((nonobj _ _ h).symm.trans ho)).elim,
      fun _ => ⟨⟨y, rfl, by rw [width_sum h8]; exact hyb⟩, ?_⟩⟩
    intro e l i j x h hi hj hx
    obtain ⟨rfl,hl⟩ := (hs _ _).mp h
    rw [h8 _ hl,hw,(parts i l hi).2 j hj] at hx
    rwa [h8 _ hl]
  · intro x h
    have e : 2 ^ (8 * ls.length) = 256 ^ ls.length := by rw [pow_mul]; rfl
    obtain ⟨⟨_,hm,hxb⟩,-⟩ := h.2 nonobj
    obtain rfl := Val.num.inj hm
    have hy : y < 256 ^ ls.length := e ▸ hyb
    rw [width_sum h8,e] at hxb
    rw [← Nat.mod_eq_of_lt hxb,← Nat.mod_eq_of_lt hy]
    apply mod_of_bytes
    intro i hi
    have hl := List.getElem?_eq_getElem hi
    have hm := List.mem_of_getElem? hl
    obtain ⟨⟨p,hp⟩,hpart⟩ := parts i _ hl
    have hs' := (hs w _).mpr ⟨rfl,hm⟩
    have hb := (h.2 nonobj).2 w _ i p (y / 256 ^ i % 256) hs' hl hp
      (by rw [h8 _ hm,hw,hpart p hp,part_eight])
    rw [h8 _ hm,part_eight] at hb
    exact Option.some.inj hb

/-- When one numeric write supplies the entire word, reading the footprint recovers that number. -/
theorem returns_whole (hs : ∀ x l, src x l ↔ x = w ∧ l ∈ ls)
    (hf : G.fp w = ls) (hw : G.wv w = .num n) (hb : n < 2 ^ (8 * ls.length))
    (h8 : ∀ l ∈ ls, (G.space l).bits = 8) (hnd : ls.Nodup) :
    ∀ x, G.Returns src ls (.num x) ↔ x = n := by
  obtain ⟨h,hu⟩ := returns_slice hs hw hb h8 fun i l hi =>
    ⟨⟨i,hf.symm ▸ hi⟩,fun p hp => by
      rw [hf] at hp
      obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨_,hp⟩ := List.getElem?_eq_some_iff.mp hp
      rw [(List.Nodup.getElem_inj_iff hnd).mp hp]⟩
  exact fun x => ⟨hu x,fun e => e ▸ h⟩

#print axioms returns_whole

end Lachesis.Exec
