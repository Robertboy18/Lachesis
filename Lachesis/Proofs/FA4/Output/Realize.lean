import Proofs.FA4.Elements
import Proofs.FA4.Output.Statement
import Proofs.FA4.Statement
import Proofs.Kit.Realizable

/-!
# Realizability on the whole launch contract

The only parameter slots large enough for a map are exactly one map
wide. Nonoverlap then identifies each entry of the launch's map list
with the entry returned by a lookup at one of those slots.
-/

namespace Lachesis.FA4.Out.Proof

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded}

theorem elements (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) :
    Realizable.Elements ℓ :=
  hc.toForward.elements (of_decode params_of hd) (by decide)

theorem barrier_counts (hd : decodeKernelText text = .ok d) : Realizable.Counts ℓ d := by
  have hi : (decodeKernelText text).toOption.map (fun d => d.body.all fun p => match p.2 with
      | .bar _ x _ => (x matches .imm _) | _ => true) = some true := by native_decide
  rw [hd] at hi
  exact Realizable.counts_of_immediate (Option.some.inj hi)

theorem realizable (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) :
    Out.realizable hd hc := by
  obtain ⟨hu,⟨n,hn⟩,hh⟩ := safe hd hc
  exact Realizable.realizable hd (single_of hd).1 (single_of hd).2
    (barrier_counts hd) (elements hd hc) hu
    ⟨n,fun rs hr E X hx ha => (hn rs hr E X hx ha).1⟩ hh

#print axioms realizable

end Lachesis.FA4.Out.Proof
