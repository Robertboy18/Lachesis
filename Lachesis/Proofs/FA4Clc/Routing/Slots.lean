import Proofs.FA4Clc.Routing.Commands
import Proofs.FA4Clc.Routing.Rounds
import Proofs.FA4.Protocol.Points

/-! # Positions of a contact along an arbitrary itinerary -/

namespace Lachesis.FA4Clc.Proof.Routing

open Front
open FA4 (Point)

variable {ℓ : KLaunch} (w : Work ℓ)

def target (i z : Nat) : Cut :=
  if i ≤ w.stream.extra then after w i z else .exit

def visits (i z : Nat) : Prop :=
  (i ≤ w.stream.extra ∧ z ≤ w.extra i + 1) ∨ (i = w.stream.extra + 1 ∧ z = 0)

def marked (t : Nat) (won : Bool) : Point → Prop
  | ⟨0,z,pc⟩ => z = 0 ∧ pc ∈ prologue (t/32)
  | ⟨i+1,z,pc⟩ => visits w i z ∧
    pc ∈ commands t won (decide (z ≤ w.masks i)) (checkpoint w i z) (target w i z)

variable {w} {t i z pc : Nat} {won : Bool}

theorem marked_peel (hi : i ≤ w.stream.extra) :
    marked w t won ⟨i+1,0,pc⟩ ↔ pc ∈ peel (t/32) won := by
  cases i <;> simp [marked,visits,target,hi,checkpoint,after,commands]

theorem marked_key (hi : i ≤ w.stream.extra) (hz : z < w.extra i) :
    marked w t won ⟨i+1,z+1,pc⟩ ↔
      pc ∈ repeatKey (t/32) won (decide (z+1 ≤ w.masks i)) := by
  simp [marked,visits,target,hi,checkpoint,after,hz,commands,show z ≤ w.extra i from hz.le]

theorem marked_tail (hi : i ≤ w.stream.extra) :
    marked w t won ⟨i+1,w.extra i+1,pc⟩ ↔ pc ∈ tail (t/32) won (t%32 == 0) := by
  simp [marked,visits,target,hi,checkpoint,after,commands]

theorem marked_drain :
    marked w t won ⟨w.stream.extra+2,0,pc⟩ ↔ pc ∈ draining (t/32) won := by
  simp [marked,visits,target,checkpoint,commands]

end Lachesis.FA4Clc.Proof.Routing
