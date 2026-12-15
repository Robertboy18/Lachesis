import Proofs.FA4.Flow.View
import Proofs.FA4.Staging.Positions

/-! # Staging sites in the finite cut certificate -/

namespace Lachesis.FA4.Staging

open Lachesis.Flow
open Cut (Frame)

instance (k z : Nat) (a : Source) : Decidable (a.valid k z) := by cases a <;> unfold Source.valid <;> infer_instance

instance (k t : Nat) (w : Bool) (z : Nat) (a : Op) : Decidable (a.valid k t w z) := by
  rcases a with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨(_|_),_⟩|_|_ <;> unfold Op.valid <;> infer_instance

def site (a : Frame) (tile : Bool) (z pc : Nat) : Option Op :=
  if tile then
    (Op.ofPC pc).filter fun op => decide (op.valid 2 a.t a.win z ∧ pc = op.pc z)
  else none

/-- The map and shared addresses are exact. Safety places no restriction on
which rows of a read-only input are requested. -/
def Op.matches (a : Frame) (c : Call) : Op → Bool
  | .load s u =>
    let sh := s.base 1 0 a.u + 16384*u
    let b := s.full 1 0 a.u
    match c with
    | ⟨.loadBox,[.lit dst,.lit src,.lit mb,.lit x,_,_,_]⟩ =>
      dst == 1024+sh && src == Front.paramGeneric+(s.idx+1)*262144 && mb == 1024+b && x == 64*u
    | _ => false
  | .store g u => decide (c = ⟨.storeBox,
      .lit (Front.paramGeneric+2359296) :: .lit (1024+(oBase g+16384*u)) :: Cut.oTerms g u⟩)
  | .vector g j => decide (c = ⟨.store .shared 4 4,[.lit (1024+vectorBase a.t g j)]⟩)
  | .proxy .. => decide (c = ⟨.fence (.proxy (.sp .shared)),[]⟩)
  | .commit _ => decide (c = ⟨.groupCommit true,[]⟩)
  | .wait g => decide (c = ⟨.asyncWait (.groupRead (1-g)),[]⟩)

end Lachesis.FA4.Staging
