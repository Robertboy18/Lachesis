import Proofs.FA4Clc.Paths.Order
import Proofs.FA4Clc.Routing.Instructions

/-!
# Checking gaps in the list of recorded instructions

A step to an unrecorded PC moves forward and crosses no recorded PC.
Synchronization instructions all appear among the recorded sites. The
other observations contribute no synchronization event.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Front Flow Flow.Barriers.Walk
open FA4 (Point)
open Routing (directions)

def adjacent (i j : Nat) := recorder.keep j ||
  (i < j && (List.range' (i+1) (j-i)).all fun pc => !recorder.keep pc)

def topology (d : KDecoded) :=
  recorder.keep 0 && (d.body.zipIdx.all fun ((g,i),pc) =>
    ((directions i).isEmpty || recorder.keep pc) && (Warp.succs pc g i).all (adjacent pc)) &&
  let code := d.body.toArray
  (List.range 16).all fun a => rows.all fun r =>
    (r.extra a).all fun pc => code[pc]?.all (fun l => (directions l.2).isEmpty)

private theorem computed : (decodeKernelText text).toOption.map topology = some true := by
  native_decide

variable {ℓ : KLaunch} {d : KDecoded} {t n pc : Nat} {w : Work ℓ} {p : Point}
  {i : Instr Nat} {g : Guard Nat} {won : Bool} (hd : decodeKernelText text = .ok d)

theorem ahead {i j : Nat} (a : adjacent i j) (off : recorder.keep j = false) :
    i < j ∧ ∀ pc, i < pc → recorder.keep pc → j < pc := by
  simp only [adjacent,off,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true'] at a
  refine ⟨a.1,?_⟩
  intro pc lo h
  by_contra bad
  exact Bool.false_ne_true ((a.2 pc (List.mem_range'.mpr ⟨pc-(i+1),by omega,by omega⟩)).symm.trans h)

include hd

private theorem line (found : d.body[pc]? = some (g,i)) :
    ((directions i).isEmpty || recorder.keep pc) = true ∧
      ∀ j ∈ Warp.succs pc g i, adjacent pc j := by
  have whole := FA4.of_decode computed hd
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp whole).1).2 _
      (List.mk_mem_zipIdx_iff_getElem?.mpr found))
  exact ⟨h,List.all_eq_true.mp k⟩

theorem first : recorder.keep 0 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
  (FA4.of_decode computed hd)).1).1

theorem keep (found : d.body[pc]? = some (g,i)) (active : directions i ≠ []) :
    recorder.keep pc :=
  (Bool.or_eq_true_iff.mp (line hd found).1).resolve_left (by simpa using active)

theorem sync (lt : t < 512) (found : d.body[p.pc]? = some (g,i))
    (active : directions i ≠ []) (mem : listed w t won p) : Routing.marked w t won p := by
  have exactPC {r : Row} (hr : r ∈ rows) (h : p.pc ∈ r.pcs t won) : p.pc ∈ r.sync t won := by
    rw [Row.pcs,List.mem_mergeSort,List.mem_append] at h
    apply h.resolve_right
    intro other
    have check := (Bool.and_eq_true_iff.mp (FA4.of_decode computed hd)).2
    have empty := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check (t/32)
      (List.mem_range.mpr (by omega))) r hr) _ other
    simp [found,active] at empty
  obtain ⟨_|j,z,k⟩ := p
  · exact ⟨mem.1,exactPC (r := .initial) List.mem_cons_self mem.2⟩
  obtain ⟨v,h⟩ := mem
  exact ⟨v,row_sync v ▸ exactPC (valid_rows v) h⟩

theorem jumps {rs : List (StepOut Loc)} {t : FA4.Thread ℓ}
    (x : Tape ((ℓ.prog d).env t) rs) (hn : n+1 < rs.length)
    (off : recorder.keep (x.st (n+1)).pc = false) :
    (x.st n).pc < (x.st (n+1)).pc ∧
      ∀ pc, (x.st n).pc < pc → recorder.keep pc → (x.st (n+1)).pc < pc := by
  obtain ⟨_,_,_,h,f⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem (Nat.lt_of_succ_lt hn)))
  rcases Warp.nextPc_mem (f.pc (x.fault_free hn)) with edge|last
  · exact ahead ((line hd h).2 _ edge) off
  obtain ⟨_,_,_,h',_⟩ := Warp.stepFacts (x.step (List.getElem?_eq_getElem hn))
  simp [last] at h'

end Lachesis.FA4Clc.Proof.Paths
