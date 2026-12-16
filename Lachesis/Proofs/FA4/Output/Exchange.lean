import Proofs.FA4.Output.Channel
import Proofs.FA4.Stats.Order
import Proofs.FA4.Output.History

/-! # The value of a statistics exchange

The store and the load of the same row and round have the same footprint.
Other writers in the same lane are either earlier stores, or must wait for
the correction lane to release this round. This also covers the two final
statistics by the same argument.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Stats

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {b b' : Cell ℓ} {t u : Thread ℓ} {w x r : E}

private theorem phase_lt (he : b.extra = b'.extra) (h : b.point true < b'.point true) :
    b.phase < b'.phase := by
  change Point.Lt _ _ at h
  have hi : b.i < b'.i ∨ b.i = b'.i ∧ b.j < b'.j := by
    simp only [Cell.point,Cell.request,Request.pc,Point.Lt,he] at h
    split_ifs at h <;> simp only [beq_iff_eq] at * <;> omega
  unfold Cell.phase
  rcases hi with hi|⟨hi,hj⟩
  · have hs := Nat.mul_le_mul_right (keys ℓ+1) hi
    rw [Nat.succ_mul] at hs
    have := b.end_le
    omega
  · rw [hi]; omega

variable (H : History d f G)

include H

theorem statistics : Stats.Trace d f :=
  Stats.trace H.book.input.decode H.book.input.contract (H.book.check Cut.Labels.stats)

theorem channel (hw : b.Uses t true) (hr : b.Uses u false) (hc : t.1 = u.1) :
    Channel f G t u (b.point true) (b.point false) b.addr := by
  apply Channel.of_exchange (b:=b) (synchronized H.matrix H.statistics) hw hr hc
    (fun {b'} h hp => phase_lt (b:=b) (b':=b') h hp)
  intro x j hj _ hn lx
  change G.In x (shared u.1 (b.addr+j)) at lx
  have h := H.book.uses H.matrix.events hn lx
  have := b.bounds
  simp only [shared,Cut.Uses] at h
  split_ifs at h <;> first | exact h | omega

#print axioms channel
end Lachesis.FA4.Out.History
