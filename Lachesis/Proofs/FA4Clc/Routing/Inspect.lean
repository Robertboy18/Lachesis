import Proofs.FA4Clc.Launch

/-!
# Further checks on the same schedule

The schedule of a checked decode is the graph returned by the generator.
Reconstructing it lets independent clients decide their own finite tests
without repeating the proof of the phase rules.
-/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Front Flow Flow.Barriers

def inspect (d : KDecoded) (test : Schedule Cut LocalWord Nat → Bool) : Bool :=
  (compile description.control d.body budget.liveness).any fun p =>
    (description.sketch.generate p budget.discovery).toOption.any fun rows =>
      test (description.sketch.graph rows)

theorem Checked.inspect {d : KDecoded} {g} (h : Checked d g) {test}
    (ok : Proof.inspect d test) : test g := by
  obtain ⟨p,rows,hp,hg,rfl⟩ := h.generated
  rw [Proof.inspect,hp,Option.any_some,hg] at ok
  exact ok

end Lachesis.FA4Clc.Proof
