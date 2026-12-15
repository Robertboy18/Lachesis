import Proofs.FA4Clc.Paths.Plan
import Proofs.FA4Clc.Contract

/-!
# Closing the data observations

Each lane may win its warp's elections. The check starts every lane
with symbolic CTA coordinates and kernel parameters and covers every
successor of the causal control refinement.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Front Flow.Barriers Flow.Barriers.Walk

def audit (d : KDecoded) :=
  (recorder.compile d.body 32).any fun p =>
    recorder.ready p && (List.range 512).all fun t => validate p t false && validate p t true

private theorem verified : (decodeKernelText text).toOption.map audit = some true := by
  native_decide

theorem closed {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    ∃ p, p.code = d.body.toArray ∧ recorder.ready p ∧
      ∀ t, t < 512 → ∀ won, validate p t won := by
  have tested := FA4.of_decode verified hd
  unfold audit at tested
  cases built : recorder.compile d.body 32 with
  | none => simp [built] at tested
  | some p =>
    rw [built,Option.any_some,Bool.and_eq_true] at tested
    refine ⟨p,Recorder.code_eq built,tested.1,?_⟩
    intro t ht won
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tested.2 t (List.mem_range.mpr ht))
    cases won
    · exact h.1
    exact h.2

#print axioms closed
end Lachesis.FA4Clc.Proof.Paths
