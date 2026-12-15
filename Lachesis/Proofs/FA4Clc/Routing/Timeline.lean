import Proofs.Kit.Barriers.Phase.Labels
import Proofs.FA4Clc.Plan

/-!
# The phase at a lane's contact

The sequence includes both contributions and acquires. A named sync has one
of each. The schedule numbers a contribution by the phase it updates and an
acquire by the number of completed phases it needs. Match the two sequences
by index, even for successive occurrences of the same word and phase.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Flow.Barriers

variable {g : Schedule Cut LocalWord Nat} {win : Nat → Nat} {t i : Nat}
  {T : List (Stamp LocalWord Nat)} {code : EventList} {m : Moment LocalWord}

/-- Include exactly the packets in this lane's projection, including the
fixed, unelected sender of the cancellation credit. -/
def listen (t : Nat) (elected : Bool) (p : Packet LocalWord Nat) :=
  p.role == t/32 && match p.action with
    | .wait _ => true
    | .send n u => seatCount elected t p.word n u == 1

def times (g : Schedule Cut LocalWord Nat) (code : EventList) (t : Nat) (elected : Bool) :=
  Moment.scan g.mode (listen t elected) code (fun _ => 0)

private theorem count (t : Nat) (win : Nat → Nat) (p : Packet LocalWord Nat) :
    (description.crew.portion win (t/32) (t%32) p).length =
      (listen t (t%32 == win (t/32)) p).toNat := by
  have one (elect : Bool) (n : Nat) (u : Upd) :
      seatCount elect t p.word n u = (seatCount elect t p.word n u == 1).toNat := by
    unfold seatCount
    split
    · rfl
    split
    · cases (t%32 == 0) <;> rfl
    cases elect <;> rfl
  change ((crew routes).portion win (t/32) (t%32) p).length = _
  simp only [Crew.portion,crew,lane,project,Nat.div_add_mod,List.flatMap_cons,
    List.flatMap_nil,List.append_nil]
  cases act : p.action with
  | wait b =>
    by_cases hr : p.role = t/32
    · simp [listen,act,hr]
    simp [listen,act,hr,beq_eq_false_iff_ne.mpr hr]
  | send n u =>
    by_cases hr : p.role = t/32
    · simpa [listen,act,hr] using one (t%32 == win (t/32)) n u
    simp [listen,act,hr,beq_eq_false_iff_ne.mpr hr]

private theorem numbered (D : description.crew.Indexed win code g.mode T)
    (t : Nat) (elect : Bool) :
    times g code t elect =
      (T.filter (listen t elect ∘ Stamp.toPacket)).map Moment.label := by
  rw [times,← D.eq,Moment.numbered _ _ D.cert]
  clear D
  induction T with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,List.filter_cons,Moment.read,Function.comp_apply]
    by_cases h : listen t elect x.toPacket <;> simp [h,ih,Moment.label]

theorem packet (D : description.crew.Indexed win code g.mode T)
    (hit : (times g code t (t%32 == win (t/32)))[i]? = some m) :
    ∃ x ∈ T, Moment.label x = m ∧ x.role = t/32 ∧
      i = description.crew.pos win code x (t%32) 0 ∧
      0 < (description.crew.localPulses x.toPacket (win x.role) (t%32)).length := by
  rw [numbered (g := g) D,List.getElem?_map] at hit
  obtain ⟨x,hx,eq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨ht,yes⟩ := List.mem_filter.mp (List.mem_of_getElem? hx)
  change listen t (t%32 == win (t/32)) x.toPacket = true at yes
  have hr : x.role = t/32 := eq_of_beq (Bool.and_eq_true_iff.mp yes).1
  have e := Moment.filtered D.cert (fun y _ => count t win y.toPacket) hx
  refine ⟨x,ht,eq,hr,?_,?_⟩
  · rw [Crew.pos,hr,Nat.add_zero,← D.eq,← e]
  have size := count t win x.toPacket
  rw [yes] at size
  rw [← hr] at size
  exact Nat.lt_of_lt_of_eq (Nat.zero_lt_one) size.symm

end Lachesis.FA4Clc.Proof.Routing
