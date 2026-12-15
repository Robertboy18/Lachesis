import Proofs.FA4Clc.Routing.Slots

/-!
# The finite sequence of turns in one CTA

A turn is a pair of tile and key indices. One extra inner index is the
tail. A final turn is the drain after the last response.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Flow.Barriers Front Mailbox
open FA4 (Thread)

variable {ℓ : KLaunch} (w : Work ℓ)

def turns : List (Nat × Nat) :=
  ((List.range (w.stream.extra+1)).flatMap fun i =>
    (List.range (w.extra i+2)).map (i,·)) ++ [(w.stream.extra+1,0)]

variable {w} {i z : Nat}

theorem mem_turns : (i,z) ∈ turns w ↔ visits w i z := by
  simp only [turns,List.mem_append,List.mem_singleton,List.mem_flatMap,List.mem_map,
    List.mem_range,Prod.mk.injEq,visits]
  constructor
  · rintro (⟨_,hi,_,hz,rfl,rfl⟩ | h)
    · exact .inl ⟨Nat.le_of_lt_succ hi,Nat.le_of_lt_succ hz⟩
    exact .inr h
  rintro (⟨hi,hz⟩ | h)
  · exact .inl ⟨i,Nat.lt_succ_of_le hi,z,Nat.lt_succ_of_le hz,rfl,rfl⟩
  exact .inr h

theorem turns_order (w : Work ℓ) : (turns w).Pairwise fun x y =>
    x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 < y.2 := by
  refine List.pairwise_append.mpr ⟨List.pairwise_flatMap.mpr ⟨?_,?_⟩,by simp,?_⟩
  · intro i _
    exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun {_ _} h => .inr ⟨rfl,h⟩)
  · apply List.pairwise_lt_range.imp
    intro i j lt x hx y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact .inl lt
  intro x hx y hy
  obtain ⟨i,hi,hx⟩ := List.mem_flatMap.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain rfl := List.mem_singleton.mp hy
  exact .inl (List.mem_range.mp hi)

theorem listed_cut (w : Work ℓ) (i z : Nat) : checkpoint w i z ∈ states := by
  have both (n : Nat) : Cut.inner (i%2) (n%6) ∈ states ∧ Cut.outer (i%2) (n%6) ∈ states := by
    constructor <;> exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨i%2,List.mem_range.mpr (Nat.mod_lt _ (by decide)),
        List.mem_flatMap.mpr ⟨n%6,List.mem_range.mpr (Nat.mod_lt _ (by decide)),by simp⟩⟩))
  cases z with
  | zero =>
    rw [checkpoint]
    split
    · exact List.mem_cons_self
    exact (both _).2
  | succ z => exact (both _).1

theorem legal_turn (visit : visits w i z) :
    target w i z ∈ Proof.next (checkpoint w i z) := by
  rcases visit with ⟨hi,hz⟩ | ⟨rfl,rfl⟩
  · rw [target,ite_eq_left hi]
    cases z with
    | zero =>
      cases i with
      | zero => exact List.mem_cons_self
      | succ i => simp [after,checkpoint,Proof.next,Nat.mod_add_mod]
    | succ z =>
      by_cases h : z < w.extra i
      · simp [after,h,checkpoint,Proof.next,Nat.mod_add_mod,Nat.add_assoc]
      have e : z = w.extra i := by omega
      subst z
      have e : w.keyStart (i+1) = w.keyStart i + (w.extra i+1) := by rw [Work.keyStart]; omega
      simp [after,checkpoint,Proof.next,e,Nat.mod_add_mod]
  simp [target,checkpoint,Proof.next]

theorem at_start : checkpoint w i z = .boot ↔ i = 0 ∧ z = 0 := by
  cases z <;> cases i <;> simp [checkpoint]

theorem key_residue (w : Work ℓ) (i z : Nat) :
    residue (checkpoint w i z) = (w.keyStart i + z)%6 := by
  cases z with
  | zero => cases i <;> rfl
  | succ _ => rfl

theorem at_turns {d : KDecoded} {g : Schedule Cut LocalWord Nat}
    (checked : Checked d g) (ok : balanced g)
    (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Stream) (t : Thread ℓ) :
    let w := Work.ofStream (ℓ := ℓ) t.1 (v t.1)
    let won := elected (Blocks.wins (ℓ := ℓ) win t.1) t.2
    predicted (ℓ := ℓ) g win v t =
      (turns w).flatMap fun j =>
        row g t.2 won (checkpoint w j.1 j.2) (target w j.1 j.2) j.1 (w.keyStart j.1 + j.2) := by
  intro w won
  rw [per_tile g checked ok win v t,turns,List.flatMap_append,List.flatMap_assoc]
  refine congrArg₂ List.append ?_ ?_
  · apply List.flatMap_congr
    intro i hi
    have le : i ≤ w.stream.extra := Nat.le_of_lt_succ (List.mem_range.mp hi)
    simp only [tile,visit,List.flatMap_map,Function.comp_def,target,ite_eq_left le]
    rfl
  simp [drain,target]
  rfl

end Lachesis.FA4Clc.Proof.Routing
