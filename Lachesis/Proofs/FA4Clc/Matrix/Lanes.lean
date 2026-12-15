import Proofs.FA4Clc.Matrix.Observe
import Proofs.FA4Clc.Matrix.Position

/-!
# Addresses of Tensor Memory transfers

The score and pack instructions use the lane's own half of the
query tile. The correction group processes both halves. Looking up
the decoded instruction and its address on the same lane fixes the
word count and all the cells the transfer touches.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front Flow Flow.Barriers
open FA4 (Point Profile Thread)
open FA4.Matrix (LaneOp)
open Paths (Row rowAt)

variable {ℓ : KLaunch} {d : KDecoded} {q : Exec.Protocol.Schedule Cut Exec.Protocol.LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Mailbox.Stream} {w : Work ℓ} {t : Thread ℓ}
  {j n a : Nat} {op : LaneOp} {b : Block w}

theorem key_row (b : Block w) :
    rowAt w b.tile b.z ∈ Paths.rows ∧ Table.key (rowAt w b.tile b.z) := by
  have hi := Nat.le_of_lt_succ b.ht
  have hz : b.z ≤ w.extra b.tile := by have := b.hz; omega
  exact ⟨Paths.valid_rows (.inl ⟨hi,hz.step⟩),by
    by_cases head : b.z = 0 <;> simp [rowAt,Table.key,hi,hz,head]⟩

private theorem listed_lane
    (valid : FA4.Matrix.Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) a b.z) :
    a/128 < 3 ∧ ∃ r ∈ Paths.rows,
      ((b.lane op j).pc,⟨op,b.g,j⟩) ∈ Table.transfers r (a/128) := by
  have hg := b.hg
  have hg' : b.g ∈ [0,1] := by simp; omega
  obtain ⟨here,main⟩ := key_row b
  obtain ⟨_,_,group⟩ := valid
  cases op
  case score | pack =>
    obtain ⟨half,hj⟩ := group
    refine ⟨by omega,_,here,?_⟩
    simp only [Table.transfers,half,hg,main,ite_true]
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr hj,?_⟩
    simp [Block.lane,Block.atKey,Table.soft_base]
  all_goals
    obtain ⟨half,hj,_⟩ := group
    refine ⟨by omega,?_⟩
  case rescaleLd | rescaleSt =>
    refine ⟨.more true false,by decide,?_⟩
    simp only [Table.transfers,half,show ¬(2:Nat) < 2 by decide,ite_false,ite_true]
    apply List.mem_flatMap.mpr
    refine ⟨b.g,hg',List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,?_⟩⟩
    simp [Block.lane,Block.afterKey]
  refine ⟨.tail true,by decide,?_⟩
  simp only [Table.transfers,half,show ¬(2:Nat) < 2 by decide,ite_false,ite_true]
  exact List.mem_flatMap.mpr ⟨b.g,hg',List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩

theorem lane_seen (hd : decodeKernelText text = .ok d) (checked : Checked d q)
    (H : Paths.ProfileOf tape win v f) (A : Table.access.Passes tape)
    (valid : FA4.Matrix.Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
    (hit : n < (runs t).length) (pos : f.pos t n = b.lane op j) :
    Seen ((ℓ.prog d).env t) ((tape t).st n) (some (b.laneEffect t.2 op j)) := by
  obtain ⟨low,r,hr,mem⟩ := listed_lane valid
  obtain ⟨eq,i,line,req,tag⟩ := Table.lane_checked hd low hr mem
  rw [← pos,H.pc hit] at line eq
  obtain ⟨vs,read,allow⟩ := A hit line rfl req
  have warp : t.2.val/32/4 = t.2.val/128 := by omega
  simp only [Table.access,warp,eq,Option.all_some,beq_iff_eq] at allow
  rw [allow] at read
  exact (Table.supply hd checked hit line tag).2 _ rfl read

theorem pack_at (b : Block w) (half : a/128 = b.g) (hj : j < 4) (won : Bool) :
    Paths.listed w a won (b.lane .pack j) := by
  have hi := Nat.le_of_lt_succ b.ht
  have hz : b.z ≤ w.extra b.tile := by have := b.hz; omega
  have lo : a/32 < 8 := by have := b.hg; omega
  have piece (s p : Nat) : p + 9*j + (if j = 3 then 4 else 0) ∈ Paths.soft s p := by
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj,by simp⟩)
  refine ⟨.inl ⟨hi,hz.step⟩,?_⟩
  by_cases head : b.z = 0 <;> by_cases small : b.z ≤ w.masks b.tile <;>
    simp [Row.pcs,rowAt,head,hi,hz,small,Block.softPC,Row.extra,lo,piece]

end Lachesis.FA4Clc.Proof.Matrix
