import Proofs.FA4Clc.Steer.Proposals
import Proofs.Kit.Barriers.Visits.Withhold
import Proofs.FA4Clc.Launch

/-! # The only unheld sparse post is a positive expectation -/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Front Flow Flow.Barriers

theorem input_mem {ℓ : KLaunch} (win : Nat → Nat → Fin 32)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    (description.crew.memberAt (ℓ := ℓ) win t).inp ∈ permissions.inputs := by
  let chosen := t.2.val%32 == (win t.1 (t.2.val/32)).val
  exact List.mem_map.mpr ⟨chosen,by cases chosen <;> simp,rfl⟩

theorem align : ∀ b ∈ shared, b % 8 = 0 := by
  decide

theorem excludes {g : Schedule Cut LocalWord Nat} {xs : EventList}
    (extra : ExpectSkippable g) (path : g.Path g.start xs) :
    permissions.Excludes description.crew xs := by
  intro p mem needed i hi win missed n u _ act
  change i < 32 at hi
  have eq : (32*p.role + i)/32 = p.role := by omega
  have narrow : wide p.word = false := by
    apply Bool.eq_false_of_not_eq_true
    intro all
    simp [Crew.localPulses,description,crew,lane,Exec.Protocol.project,act,eq,seatCount,all] at missed
  apply Bool.eq_false_of_not_eq_true
  simp only [permissions,narrow,Bool.false_or,Bool.and_eq_true,beq_iff_eq]
  rintro ⟨word,rfl⟩
  exact extra path mem word n act needed

#print axioms excludes
end Lachesis.FA4Clc.Proof
