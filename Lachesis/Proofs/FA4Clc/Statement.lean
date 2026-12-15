import Proofs.FA4Clc.Memory
import Proofs.FA4Clc.Progress
import Proofs.FA4.Elements
import Proofs.Kit.Realizable

/-!
# Safety and existence of a complete execution

The maximal-run argument in `Realizable.realizable` applies to the program
including its cancellation requests. It needs a bound on admitted prefixes,
a valid continuation for every live thread and exclusion of hangs. The
remaining hypotheses follow from the decoded code and the launch contract.
-/

namespace Lachesis.FA4Clc

open Lachesis.Front

/-- A complete family of runs with one admitted execution. A thread of a
cancelled cluster is complete without taking any steps. -/
def realizable (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ runs, (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Runs runs ∧
    ∃ (E : Type) (X : Exec _ E), (ℓ.prog d).Executes runs X ∧ X.Admitted

/-- There is a complete admitted execution at every launch in the contract. -/
theorem complete {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {ℓ : KLaunch} (hc : Contract ℓ d) : realizable ℓ d := by
  have hi : (decodeKernelText text).toOption.map (fun d => d.body.all fun p => match p.2 with
      | .bar _ x _ => (x matches .imm _) | _ => true) = some true := by native_decide
  exact Realizable.realizable hd (single_of hd).1 (single_of hd).2
    (Realizable.counts_of_immediate (FA4.of_decode hi hd))
    (hc.toForward.elements (FA4.of_decode params_of hd) (by decide))
    (Proof.defined_steps hd hc)
    ⟨Proof.bound ℓ d,fun rs hr E G he adm t => (Proof.advances hd hc hr he adm t).1⟩
    (Proof.responds hd hc).no_hang

/-- Every admitted prefix is bounded and free of races, reads of leftover
contents and other wrong steps. Each live thread has a valid next step,
no run hangs under D-FAIR, and no complete run faults. This includes
every assignment of cancelled clusters to running CTAs. -/
theorem safe {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Contract ℓ d) :
    (ℓ.prog d).Safe :=
  ⟨Proof.defined_steps hd hc,
    ⟨Proof.bound ℓ d,fun _ hr _ _ he ha => Proof.prefixes hd hc hr he ha⟩,
    (Proof.responds hd hc).no_hang⟩

#print axioms complete
#print axioms safe

end Lachesis.FA4Clc
