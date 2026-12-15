import Proofs.FA4Clc.Routing.Frames

/-!
# Instantiating a checked edge at a tile and key

The entry and the first peeled key share an edge. All other edges have
one outer index and one inner index. Lifting their local rows shifts
positions by those two indices and phases by the accumulated counts.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Flow.Barriers Front
open FA4 (Point Thread Profile)

variable {ℓ : KLaunch}

def shift (i z : Nat) (p : Point) : Point := ⟨i+p.outer,z+p.inner,p.pc⟩

def stops (w : Work ℓ) (t : Nat) (won : Bool) (i z : Nat) :=
  positions t won (decide (z ≤ w.masks i)) (checkpoint w i z) (target w i z)

def segment (d : KDecoded) (g : Schedule Cut LocalWord Nat) (w : Work ℓ)
    (t : Nat) (won : Bool) (i z : Nat) :=
  let xs := expand d.body.toArray (stops w t won i z)
  let ms := profileAt g t won (checkpoint w i z) (target w i z)
  (pair xs ms).map fun a => (shift i z a.1,Moment.add (base i (w.keyStart i + z)) a.2)

def indexed (d : KDecoded) (g : Schedule Cut LocalWord Nat) (w : Work ℓ)
    (t : Nat) (won : Bool) :=
  (turns w).flatMap fun j => segment d g w t won j.1 j.2

variable {d : KDecoded} {g : Schedule Cut LocalWord Nat} {w : Work ℓ}
  {t i z : Nat} {won : Bool} {p : Point} {y : Direction}

private theorem stop_iff :
    p ∈ stops w t won i z ↔
      (i = 0 ∧ z = 0 ∧ ∃ pc ∈ prologue (t/32), Point.mk 0 0 pc = p) ∨
      ∃ pc ∈ commands t won (decide (z ≤ w.masks i)) (checkpoint w i z) (target w i z),
        Point.mk 1 0 pc = p := by
  simp only [stops,positions,List.mem_append,List.mem_ite_nil_right,List.mem_map,at_start,and_assoc]

theorem at_stop (h : p ∈ stops w t won i z) :
    (shift i z p).outer-1 = i ∧ (shift i z p).inner = z ∧
    ((shift i z p).outer = 0 → z = 0) := by
  rcases stop_iff.mp h with ⟨rfl,rfl,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> simp [shift]

theorem marked_iff :
    marked w t won p ↔ ∃ i z, visits w i z ∧ ∃ x ∈ stops w t won i z, shift i z x = p := by
  constructor
  · obtain ⟨(_|i),z,pc⟩ := p
    · rintro ⟨rfl,hp⟩
      exact ⟨0,0,.inl ⟨Nat.zero_le _,Nat.zero_le _⟩,_,stop_iff.mpr (.inl ⟨rfl,rfl,pc,hp,rfl⟩),rfl⟩
    rintro ⟨hv,hp⟩
    exact ⟨i,z,hv,_,stop_iff.mpr (.inr ⟨pc,hp,rfl⟩),rfl⟩
  rintro ⟨i,z,hv,x,hx,rfl⟩
  rcases stop_iff.mp hx with ⟨rfl,rfl,_,hp,rfl⟩ | ⟨_,hp,rfl⟩
  · exact ⟨rfl,hp⟩
  exact ⟨hv,hp⟩

private theorem shift_order {a b : Point × Direction} (i z : Nat) (lt : earlier a b) :
    earlier (shift i z a.1,a.2) (shift i z b.1,b.2) := by
  rcases lt with lt | ⟨eq,s,w⟩
  · left
    change Point.Lt _ _ at lt ⊢
    simp only [Point.Lt,shift] at lt ⊢
    omega
  exact .inr ⟨congrArg (shift i z) eq,s,w⟩

variable (ok : calibrated d g) (lt : t < 512)

include ok lt

theorem at_segment (hv : visits w i z) (won : Bool) :
    let ss := stops w t won i z
    let xs := expand d.body.toArray ss
    let ps := segment d g w t won i z
    let k := w.keyStart i + z
    xs.Pairwise earlier ∧
      ps.map Prod.snd = row g t won (checkpoint w i z) (target w i z) i k ∧
      keys ps = xs.map (fun x => (shift i z x.1,x.2)) ∧
      ∀ p ∈ ss, ∀ s, catalog (t/32) (k%6) p.pc = some (relative (base i k) s) →
        named d p.pc s ∧ ∀ m ∈ stamps s, (shift i z p,m) ∈ ps := by
  intro ss xs ps k
  obtain ⟨order,time,key,source⟩ := matchesEdge.correct
    (calibrated.edge ok lt (listed_cut w i z) (legal_turn hv) won (decide (z ≤ w.masks i)))
  refine ⟨order,?_,?_,?_⟩
  · simpa only [k,ps,stops,segment,row,profileAt,List.map_map,Function.comp_def] using
      congrArg (List.map (Moment.add (base i k))) time
  · simpa only [xs,ss,stops,ps,Moment.add,segment,keys,List.map_map,Function.comp_def] using
      congrArg (List.map fun x : Point × Direction => (shift i z x.1,x.2)) key
  intro p hp s eq
  rw [key_residue] at source
  obtain ⟨cmd,each⟩ := source p hp _ eq
  refine ⟨by simpa only [named,relative_accepts] using cmd,?_⟩
  intro m hm
  rw [← relative_stamps (base i k) s] at hm
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact List.mem_map.mpr ⟨_,each u hu,rfl⟩

theorem segment_keys (hv : visits w i z) :
    (p,y) ∈ keys (segment d g w t won i z) ↔
      (∃ x ∈ stops w t won i z, shift i z x = p) ∧ y ∈ accesses d.body.toArray p.pc := by
  rw [(at_segment ok lt hv won).2.2.1]
  constructor
  · intro h
    obtain ⟨⟨x,v⟩,hx,eq⟩ := List.mem_map.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hpc,hv⟩ := mem_expand.mp hx
    exact ⟨⟨x,hpc,rfl⟩,hv⟩
  rintro ⟨⟨x,hx,rfl⟩,hy⟩
  exact List.mem_map.mpr ⟨(x,y),mem_expand.mpr ⟨hx,hy⟩,rfl⟩

theorem indexed_keys :
    (p,y) ∈ keys (indexed d g w t won) ↔ marked w t won p ∧ y ∈ accesses d.body.toArray p.pc := by
  rw [keys,indexed,List.map_flatMap,marked_iff]
  constructor
  · intro mem
    obtain ⟨⟨i,z⟩,hv,hp⟩ := List.mem_flatMap.mp mem
    obtain ⟨position,dir⟩ := (segment_keys ok lt (mem_turns.mp hv)).mp hp
    exact ⟨⟨i,z,mem_turns.mp hv,position⟩,dir⟩
  rintro ⟨⟨i,z,hv,pos⟩,dir⟩
  exact List.mem_flatMap.mpr ⟨(i,z),mem_turns.mpr hv,(segment_keys ok lt hv).mpr ⟨pos,dir⟩⟩

theorem indexed_order (w : Work ℓ) (won : Bool) :
    (keys (indexed d g w t won)).Pairwise earlier := by
  rw [keys,indexed,List.map_flatMap,List.pairwise_flatMap]
  constructor
  · rintro ⟨i,z⟩ hv
    change (keys (segment d g w t won i z)).Pairwise earlier
    obtain ⟨ordered,_,eq,_⟩ := at_segment ok lt (mem_turns.mp hv) won
    rw [eq]
    exact List.pairwise_map.mpr (ordered.imp (shift_order i z))
  apply (turns_order w).imp_of_mem
  rintro ⟨i,z⟩ ⟨j,z'⟩ hv hv' before ⟨p,x⟩ hp ⟨q,y⟩ hq
  obtain ⟨⟨p',ha,rfl⟩,_⟩ := (segment_keys ok lt (mem_turns.mp hv)).mp hp
  obtain ⟨⟨q',hb,rfl⟩,_⟩ := (segment_keys ok lt (mem_turns.mp hv')).mp hq
  have a := at_stop ha
  have b := at_stop hb
  left
  change Point.Lt (shift i z p') (shift j z' q')
  change i < j ∨ i = j ∧ z < z' at before
  unfold Point.Lt
  omega

theorem indexed_time (w : Work ℓ) (won : Bool) :
    (indexed d g w t won).map Prod.snd =
      (turns w).flatMap fun j =>
        row g t won (checkpoint w j.1 j.2) (target w j.1 j.2) j.1 (w.keyStart j.1 + j.2) := by
  rw [indexed,List.map_flatMap]
  apply List.flatMap_congr
  rintro ⟨i,z⟩ hv
  exact (at_segment ok lt (mem_turns.mp hv) won).2.1

theorem indexed_site {s : FA4.Site} (mem : marked w t won p)
    (eq : catalog (t/32) (cursor w p%6) p.pc = some (relative (base (p.outer-1) (cursor w p)) s)) :
    named d p.pc s ∧ ∀ m ∈ stamps s, (p,m) ∈ indexed d g w t won := by
  obtain ⟨i,z,hv,x,hx,rfl⟩ := marked_iff.mp mem
  obtain ⟨a,b,_⟩ := at_stop hx
  simp only [cursor,a,b] at eq
  obtain ⟨code,here⟩ := (at_segment ok lt hv won).2.2.2 x hx s eq
  exact ⟨code,fun m hm => List.mem_flatMap.mpr ⟨(i,z),mem_turns.mpr hv,here m hm⟩⟩

end Lachesis.FA4Clc.Proof.Routing
