import Proofs.FA4Clc.Paths.Plan
import Proofs.FA4Clc.Paths.Prefix
import Proofs.FA4Clc.Routing.Slots

/-!
# Numbering the observations of a CTA

The last masked iteration and the peeled key may both fall through
to the test at the head of the unmasked loop. That test belongs to
the next row, even on a tile with no unmasked keys.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Front Flow.Barriers.Walk
open FA4 (Point)
open Routing (visits marked)

variable {ℓ : KLaunch} (w : Work ℓ) (t : Nat) (won : Bool)

def rowAt (i z : Nat) : Row :=
  if i ≤ w.stream.extra then
    if z = 0 then .peel
    else if z ≤ w.extra i then .more (decide (z ≤ w.masks i)) (decide (z = w.masks i+1))
    else .tail (decide (w.extra i ≤ w.masks i))
  else .drain

def batch (i z : Nat) (a : List Record) : List Slot :=
  a.map fun r => ⟨⟨i,z,r.pc⟩,r.values⟩

def opening := batch 0 0 (entries t won .initial false 0)

def page (i z : Nat) := batch (i+1) z
  (entries t won (rowAt w i z) (z == 1) ((w.keyStart i+z)%6))

def chapter (i : Nat) := (List.range (w.extra i+2)).flatMap (page w t won i)

def book :=
  opening t won ++ ((List.range (w.stream.extra+1)).flatMap (chapter w t won) ++
    page w t won (w.stream.extra+1) 0)

def listed : Point → Prop
  | ⟨0,z,pc⟩ => z = 0 ∧ pc ∈ Row.initial.pcs t won
  | ⟨i+1,z,pc⟩ => visits w i z ∧ pc ∈ (rowAt w i z).pcs t won

def values : Point → Option (List Nat)
  | ⟨0,_,pc⟩ => data t won false 0 pc
  | ⟨i+1,z,pc⟩ => data t won (z == 1) ((w.keyStart i+z)%6) pc

variable {w t won} {i z pc : Nat} {vs : Option (List Nat)} {p : Point}

theorem tags (a : List Record) : (batch i z a).map Slot.tag = a := by
  simp [batch,List.map_map,Function.comp_def,Slot.tag]

private theorem mem_batch {j k r b n} :
    (⟨⟨i,z,pc⟩,vs⟩ : Slot) ∈ batch j k (entries t won r b n) ↔
      j = i ∧ k = z ∧ pc ∈ r.pcs t won ∧ data t won b n pc = vs := by
  simp only [batch,entries,List.mem_map,Slot.mk.injEq,FA4.Point.mk.injEq]
  constructor
  · rintro ⟨a,⟨v,hv,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩
    exact ⟨rfl,rfl,hv,rfl⟩
  rintro ⟨rfl,rfl,h,rfl⟩
  exact ⟨_,⟨_,h,rfl⟩,⟨rfl,rfl,rfl⟩,rfl⟩

theorem contains :
    (⟨p,vs⟩ : Slot) ∈ book w t won ↔ listed w t won p ∧ values w t won p = vs := by
  obtain ⟨_|i,z,pc⟩ := p
  · simp [book,listed,values,opening,chapter,page,List.mem_flatMap,mem_batch,eq_comm,and_assoc]
  simp only [book,listed,values,opening,chapter,page,List.mem_append,List.mem_flatMap,
    List.mem_range,mem_batch,Nat.succ.injEq,Nat.zero_ne_add_one,false_and,false_or]
  constructor
  · rintro (⟨j,hj,k,hk,rfl,rfl,h,e⟩|⟨rfl,rfl,h,e⟩)
    · exact ⟨⟨.inl ⟨Nat.le_of_lt_succ hj,Nat.le_of_lt_succ hk⟩,h⟩,e⟩
    exact ⟨⟨.inr ⟨rfl,rfl⟩,h⟩,e⟩
  rintro ⟨⟨(⟨hi,hz⟩|⟨rfl,rfl⟩),h⟩,e⟩
  · exact .inl ⟨_,Nat.lt_succ_of_le hi,_,Nat.lt_succ_of_le hz,rfl,rfl,h,e⟩
  exact .inr ⟨rfl,rfl,h,e⟩

theorem Listed.slot (h : listed w t won p) : ⟨p,values w t won p⟩ ∈ book w t won :=
  contains.mpr ⟨h,rfl⟩

theorem row_sync (h : visits w i z) :
    (rowAt w i z).sync t won =
    Routing.commands t won (decide (z ≤ w.masks i)) (Routing.checkpoint w i z) (Routing.target w i z) := by
  rcases h with ⟨hi,hz⟩|⟨rfl,rfl⟩
  · cases z with
    | zero =>
      cases i <;> simp [rowAt,hi,Routing.target,Routing.after,Routing.checkpoint,
        Routing.commands,Row.sync]
    | succ z =>
      by_cases small : z < w.extra i
      · simp [rowAt,hi,small,Nat.succ_le_of_lt small,Row.sync,Routing.target,
          Routing.after,Routing.checkpoint,Routing.commands]
      have last : z = w.extra i := by omega
      subst z
      simp [rowAt,hi,Row.sync,Routing.target,Routing.after,Routing.checkpoint,Routing.commands]
  simp [rowAt,Row.sync,Routing.target,Routing.checkpoint,Routing.commands]

theorem listed_sync (hp : marked w t won p) : listed w t won p := by
  obtain ⟨_|i,z,pc⟩ := p
  · obtain ⟨rfl,h⟩ := hp
    exact ⟨rfl,by simp [Row.pcs,Row.sync,h]⟩
  obtain ⟨v,h⟩ := hp
  exact ⟨v,by simp [Row.pcs,row_sync v,h]⟩

end Lachesis.FA4Clc.Proof.Paths
