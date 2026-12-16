import Proofs.FA4Clc.Paths.Book

/-!
# From a refined itinerary to the numbered observations

The residue of the live key counter at a cut is the number of
preceding keys modulo six. The final product in a tile therefore uses
the residue at the tail, even if the tile had just its peeled key.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Front Flow.Barriers.Walk
open Recorder (script)

variable {ℓ : KLaunch} (w : Work ℓ) (t : Nat) (won : Bool)

def following (i z : Nat) :=
  if z < w.extra i then w.inside i (w.keyStart i) (z+1)
  else w.entering (i+1) (w.keyStart (i+1))

private theorem inside (i z : Nat) : (w.inside i (w.keyStart i) z).key =
    (w.part i z,i%2,(w.keyStart i+(z+1))%6) := by
  simp only [Work.inside,Work.atCut,Work.key,Work.part,Nat.add_assoc,Nat.add_comm 1 z]
  split_ifs <;> first | rfl | contradiction

private theorem part (i z : Nat) : (following w i z).key.1 = w.following i z := by
  unfold following Work.following
  split
  · rw [inside]
  simp [Work.entering,Work.atCut,Work.key]

private theorem more (i z : Nat) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i) :
    row (w.part i z) (w.following i z) = rowAt w i (z+1) := by
  have trans : (w.part i z != .plain) = decide (z ≤ w.masks i) := by
    rw [Bool.eq_iff_iff]
    unfold Work.part
    split_ifs <;> simp_all
  by_cases next : z < w.extra i
  · rw [Work.following,ite_eq_left next,rowAt,ite_eq_left hi,ite_eq_right (Nat.succ_ne_zero _),ite_eq_left (Nat.succ_le_of_lt next)]
    by_cases m : z+1 ≤ w.masks i
    · have h : w.part i (z+1) = .masked := by simp [Work.part,m]
      simp [h,row,m,show z ≠ w.masks i by omega]
    have h : w.part i (z+1) = .plain := by simp [Work.part,m]
    simp only [h,row,trans,decide_eq_false m]
    apply congrArg (Row.more false)
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    omega
  have eq : z = w.extra i := by omega
  subst z
  simp only [rowAt,ite_eq_left hi,Nat.succ_ne_zero,ite_false,Nat.not_succ_le_self,
    Work.following,lt_self_iff_false,row,trans]

private theorem next_page (i z : Nat) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i) :
    (need t won (w.inside i (w.keyStart i) z).key (following w i z).key).map
      (Record.eval (w.inside i (w.keyStart i) z).valuation) =
      (page w t won i (z+1)).map Slot.tag := by
  have zero : (w.part i z == .peel) = (z+1 == 1) := by
    unfold Work.part
    split_ifs <;> simp_all
  have first : w.part i z ≠ .entry := by unfold Work.part; split_ifs <;> simp
  simp only [need,inside,first,ite_false,List.nil_append,part,more w i z hi hz,zero,page,tags,Nat.add_sub_cancel]
  rfl

private theorem chunk (i z n : Nat) (hi : i ≤ w.stream.extra)
    (endKey : z+n = w.extra i) (xs : List Work.Stop) :
    script (need t won) (w.inside i (w.keyStart i) z) (w.chunk i (w.keyStart i) z n xs) =
      ((List.range' (z+1) (n+1)).flatMap (page w t won i)).map Slot.tag ++
        script (need t won) (w.entering (i+1) (w.keyStart (i+1))) xs := by
  induction n generalizing z with
  | zero =>
    have eq : z = w.extra i := by omega
    subst z
    have first := next_page w t won i (w.extra i) hi le_rfl
    simp [following] at first
    rw [Work.chunk,script,List.range'_succ,List.flatMap_cons,List.map_append]
    simp only [List.range'_zero,List.flatMap_nil,List.map_nil,List.append_nil]
    exact congrArg (· ++ _) first
  | succ n ih =>
    have lt : z < w.extra i := by omega
    have first := next_page w t won i z hi lt.le
    simp only [following,ite_eq_left lt] at first
    rw [Work.chunk,script,first,ih (z+1) (by omega)]
    simp only [List.range'_succ,List.flatMap_cons,List.map_append,List.append_assoc]

private theorem opening_page (i : Nat) (hi : i ≤ w.stream.extra) :
    (need t won (w.entering i (w.keyStart i)).key (w.inside i (w.keyStart i) 0).key).map
      (Record.eval (w.entering i (w.keyStart i)).valuation) =
    (if i = 0 then (opening w t won).map Slot.tag else []) ++ (page w t won i 0).map Slot.tag := by
  cases i <;> simp [need,Work.entering,Work.atCut,Work.key,
    Work.keyStart,opening,page,tags,rowAt,row,hi] <;> rfl

private theorem script_eq (i n : Nat) (eq : i+n = w.stream.extra+1) :
    script (need t won) (w.entering i (w.keyStart i)) (w.path i (w.keyStart i) n) =
      (if i = 0 then (opening w t won).map Slot.tag else []) ++
        (((List.range' i n).flatMap (chapter w t won)) ++
          page w t won (w.stream.extra+1) 0).map Slot.tag := by
  induction n generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    simp [Work.path,script,need,Work.halt,Work.entering,Work.atCut,Work.key,row,
      page,tags,rowAt]
    rfl
  | succ n ih =>
    have hi : i ≤ w.stream.extra := by omega
    rw [Work.path,script,opening_page w t won i hi,chunk w t won i 0 _ hi (Nat.zero_add _)]
    change _ ++ (_ ++ script _ (w.entering (i+1) (w.keyStart (i+1)))
      (w.path (i+1) (w.keyStart (i+1)) n)) = _
    rw [ih (i+1) (by omega),List.range'_succ,List.flatMap_cons]
    simp only [chapter,List.range_eq_range',List.range'_succ,List.flatMap_cons,List.map_append,
      Nat.succ_ne_zero,ite_false,List.nil_append,List.append_assoc]

theorem itinerary :
    script (need t won) (w.entering 0 0) w.route = (book w t won).map Slot.tag := by
  simpa only [Work.route,Work.keyStart,book,List.map_append,List.range_eq_range',ite_true] using
    script_eq w t won 0 (w.stream.extra+1) (Nat.zero_add _)

end Lachesis.FA4Clc.Proof.Paths
