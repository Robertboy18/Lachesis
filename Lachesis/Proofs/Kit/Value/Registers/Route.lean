import Proofs.Kit.Value.Registers.Path

/-!
# Checking a short sequence of control transfers

A path between data segments may have branches. It suffices to know that
the other targets could not have occurred before the next segment.
-/

namespace Lachesis.Flow

open Lachesis.Warp

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {i j n : Nat} {pc : Nat → Nat} {code : List Line}

def Tape.route (code : List Line) (pc : Nat → Nat) (n : Nat) : List Line :=
  (List.range n).map fun k => code[pc k]?.getD (none,.trap)

def Tape.followsRoute (code : List Line) (pc : Nat → Nat) (n avoid : Nat) : Bool :=
  (List.range n).all fun k => code[pc k]?.any fun l =>
    (succs (pc k) l.1 l.2).all fun q => q == pc (k+1) || q == avoid

theorem Tape.bridge {avoid : Nat} (x : Tape e rs) (hc : followsRoute e.code pc n avoid)
    (hi : i < j) (hj : j < rs.length) (ha : (x.st i).pc = pc 0)
    (hb : ∀ k < n, (x.st j).pc ≠ pc k)
    (hx : ∀ k, i < k → k ≤ j → (x.st k).pc ≠ avoid) :
    i+n ≤ j ∧ (x.st (i+n)).pc = pc n ∧ Origin.Segment x i (route e.code pc n) := by
  have hp (k) (hk : k ≤ n) : i+k ≤ j ∧ (x.st (i+k)).pc = pc k := by
    induction k with
    | zero => simpa using And.intro hi.le ha
    | succ k ih =>
      obtain ⟨hle,hpc⟩ := ih (by omega)
      have he : i+k ≠ j := fun he => hb k hk (he ▸ hpc)
      obtain ⟨g,z,hl,hs,_,_⟩ := x.next (i := i+k) (by omega)
      have hh := List.all_eq_true.mp hc k (List.mem_range.mpr hk)
      rw [hpc] at hl hs
      simp only [hl,Option.any_some,List.all_eq_true,Bool.or_eq_true,beq_iff_eq] at hh
      exact ⟨by omega,(hh _ hs).resolve_right (hx _ (by omega) (by omega))⟩
  obtain ⟨hn,he⟩ := hp n le_rfl
  refine ⟨hn,he,x.live_of_lt (by simpa [route] using lt_of_le_of_lt hn hj),?_⟩
  intro k l hl
  have hk := (List.getElem?_eq_some_iff.mp hl).1
  simp only [route,List.length_map,List.length_range] at hk
  obtain ⟨g,z,hz,_⟩ := x.next (i := i+k) (by omega)
  rw [(hp k hk.le).2] at hz ⊢
  simpa [route,hk,hz] using hl

theorem Origin.Segment.unchanged (h : Segment x i code) {r : Nat} (hj : j ≤ code.length)
    (hc : (code.drop j).all fun l => !(writesOf l.2).contains r) :
    (x.st (i+code.length)).regs r = (x.st (i+j)).regs r := by
  have hs (k : Nat) (hk : j ≤ k) (hk' : k ≤ code.length) :
      (x.st (i+k)).regs r = (x.st (i+j)).regs r := by
    classical
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hle ih =>
      have huv := h.live.earlier (Nat.add_le_add_left hk' i)
      obtain ⟨_,g,z,hl,hf⟩ := stepFacts (x.step (List.getElem?_eq_getElem huv.1))
      have hg := List.getElem?_eq_getElem (show k < code.length from hk')
      have he : code[k]? = some (g,z) := hg.trans ((h.line hg).symm.trans hl)
      have hm : (code.drop j)[k-j]? = some (g,z) := by
        rwa [List.getElem?_drop,Nat.add_sub_of_le hle]
      have hn : r ∉ writesOf z := by simpa using List.all_eq_true.mp hc _ (List.mem_of_getElem? hm)
      exact (hf.regs huv.2 r hn).trans (ih (by omega))
  exact hs _ hj le_rfl

end Lachesis.Flow
