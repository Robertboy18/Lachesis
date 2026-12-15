import Proofs.FA4Clc.Matrix.Observe

/-!
# The elected engine's operands

The first product writes a fresh S or O accumulator. QK and PV use
successive slots in the K/V ring, so the residue on entry to the
following visit also identifies the slot of the preceding V.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread)
open Paths (listed Row rowAt mulPC)
open FA4.Matrix (Engine)

variable {ℓ : KLaunch} {d : KDecoded} {q : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Mailbox.Stream} {w : Work ℓ} {t : Thread ℓ}
  {j n a pc : Nat} {g : Guard Nat} {z : Instr Nat} {won : Bool}
  {o : Bool} {b : Block w}

private theorem mul_pc (o e : Bool) (ha : a < 2) (hj : j < 8) :
    mulPC o e a j ∈ Paths.multiplies o e :=
  List.mem_flatMap.mpr ⟨a,by simp; omega,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩

theorem multiply_at (b : Block w) (o : Bool) (warp : a/32 = 12) (hj : j < 8) :
    listed w a won (b.mul o j) := by
  have hi := Nat.le_of_lt_succ b.ht
  have hz := b.hz
  have mem := fun o e => mul_pc o e b.hg hj
  cases o
  · refine ⟨.inl ⟨hi,by change b.z+0 ≤ _; omega⟩,?_⟩
    by_cases head : b.z = 0
    · simp [Row.pcs,rowAt,hi,head,Row.extra,warp,mem]
    simp [Row.pcs,rowAt,hi,head,show (b.z == 0) = false by simpa using head,show b.z ≤ w.extra b.tile by omega,Row.extra,warp,mem]
  refine ⟨.inl ⟨hi,by change b.z+1 ≤ _; omega⟩,?_⟩
  by_cases last : b.z+1 = 1+w.extra b.tile
  · simp [Row.pcs,rowAt,hi,Row.extra,warp,last,mem]
  simp [Row.pcs,rowAt,hi,Row.extra,warp,last,show b.z+1 ≤ w.extra b.tile by omega,mem]

private theorem operand_index (k z : Nat) (o : Bool) :
    (2*((k+(z+o.toNat))%6)+2*o.toNat)%3 = (2*(k+z)+o.toNat)%3 := by
  cases o <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem selected (hd : decodeKernelText text = .ok d) (b : Block w)
    (o : Bool) (hj : j < 8) (a : Nat) (won : Bool) :
    Paths.values w a won (b.mul o j) = if won then some (b.mulEffect o j).args else none := by
  let edge := if o then decide (b.z+1 = 1+w.extra b.tile) else b.z == 0
  obtain ⟨⟨lo,hi⟩,eq,-⟩ := Table.product_checked hd o edge b.hg hj
  change Paths.data a won (b.z+o.toNat == 1) ((w.keyStart b.tile+(b.z+o.toNat))%6)
      (mulPC o edge b.g j) = _
  have range : (decide (874 ≤ mulPC o edge b.g j) && decide (mulPC o edge b.g j ≤ 1297)) = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,decide_eq_true hi⟩
  simp only [Paths.data,range,ite_true,eq,operand_index,Block.mulEffect,Block.phase]
  cases o
  · rfl
  rw [show (b.z+true.toNat == 1) = (b.z == 0) by simp]

variable (hd : decodeKernelText text = .ok d) (checked : Checked d q)
  (H : Paths.ProfileOf tape win v f)
  (home : w = Work.ofStream (ℓ := ℓ) w.home (v w.home))

include hd checked H home

theorem multiply (eng : Engine f w.home.val t) (hj : j < 8) (hit : n < (runs t).length)
    (pos : f.pos t n = b.mul o j) :
    Seen ((ℓ.prog d).env t) ((tape t).st n) (some (b.mulEffect o j)) := by
  obtain ⟨_,_,g,z,line,ok⟩ := Table.product_checked hd o
    (if o then decide (b.z+1 = 1+w.extra b.tile) else b.z == 0) b.hg hj
  change d.body[(b.mul o j).pc]? = some (g,z) at line
  have inputs := H.seen home (Fin.ext eng.cta) hit pos (multiply_at b o eng.warp hj) line
  rw [selected hd b o hj,eng.wins,ite_eq_left rfl] at inputs
  rw [← pos,H.pc hit] at line
  split at inputs
  · rename_i active
    exact (Table.supply hd checked hit line ok).2 _ active inputs
  cases inputs

theorem winner (atC : t.1 = w.home) (warp : t.2.val/32 = 12) (hj : j < 8)
    (hit : n < (runs t).length) (pos : f.pos t n = b.mul o j)
    (line : d.body[((tape t).st n).pc]? = some (g,z))
    (on : g.eval ((ℓ.prog d).env t) ((tape t).st n) = some true) : f.wins t := by
  obtain ⟨_,_,g',z',loc,ok⟩ := Table.product_checked hd o
    (if o then decide (b.z+1 = 1+w.extra b.tile) else b.z == 0) b.hg hj
  change d.body[(b.mul o j).pc]? = some (g',z') at loc
  have inputs := H.seen home atC hit pos (multiply_at b o warp hj) loc
  rw [← pos,H.pc hit] at loc
  cases loc.symm.trans line
  rw [selected hd b o hj,ite_eq_left on] at inputs
  have yes := (Table.supply hd checked hit line ok).1
  rw [inputs] at yes
  simpa using yes

end Lachesis.FA4Clc.Proof.Matrix
