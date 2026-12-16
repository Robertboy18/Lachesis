import Proofs.FA4.Matrix.Order
import Proofs.FA4.Output.PV.Lane
import Proofs.FA4.Output.Pipeline

/-! # Last writes to S

There are two consumers of an accumulator result. The next MMA reads C
when another reduction piece remains. Otherwise the lane reads the score.
An intervening pack could only come from a different phase or from a
later instruction in that very lane.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  (H : History d f G)

include H

theorem facts (c : Nat) : (timeline f G c).Facts c d f G where
  toHandoffs := H.matrix.handoffs c
  admitted := H.matrix.admitted
  groups b := b.hg
  inject := Block.phase_inj
  oneProduct a hr hp := Single.mma (H.matrix.multiply (a.engine.mul _ _ a.piece) hr hp)
  oneLane {t i e b j op row col n a} m hr hp := by
    have rec₀ := H.matrix.matrix.record hr (.inr (hp.symm ▸ m.transfer))
    rw [hp] at rec₀
    rcases rec₀ with ⟨hm,-⟩ | ⟨-,⟨_,_,_,ho⟩,us,hu,hsize,ha⟩
    · exact (m.transfer.not_multiply hm).elim
    exact Single.lane (y:=.issue (laneIssue (b.lane op j).pc))
      (by rw [ho]; rfl) hu hsize ha
  mul_lt {b b' o j k} h := by
    rcases h with h|⟨rfl,h⟩
    · exact Block.mul_before o h
    exact b.mul_lt o h
  lane_lt := (H.matrix.handoffs c).lane_order Block.tile Block.z (fun _ => keys ℓ)
    Block.phase_lt Block.phase_inj (by intro b op j; cases op <;> exact ⟨rfl,rfl⟩) (fun m => m.valid)
    (by intro b j k hj; simp only [Block.lane,Lane.site,Lane.pc]; split_ifs <;> omega)
    (by intro b j; simp [Block.lane,Lane.site,Lane.pc]; split <;> omega)
  bounds tw tr hl hl' hn lx := by
    rcases H.allocator.cell hn lx with span | touch
    · cases span with
      | grant ht he =>
        obtain ⟨_,ht',_,hh⟩ := H.allocator.granted H.matrix tw hl
        cases ht.unique ht'
        exact .inl (hh he)
      | free ht he => exact .inr (.inl (H.allocator.finished H.matrix tr hl' ht he))
    exact .inr (.inr touch)

#print axioms facts

end Lachesis.FA4.Out.History
