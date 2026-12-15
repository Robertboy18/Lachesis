import Proofs.FA4Clc.Write.Labels
import Proofs.FA4Clc.Write.Verified
import Proofs.FA4Clc.Steer.Result
import Proofs.Kit.Barriers.Asserts.Dispatch

/-! # The six remaining instructions and all checked observations -/

namespace Lachesis.FA4Clc.Proof.Out
open Flow Flow.Barriers Flow.Barriers.Walk Mailbox Front Exec.Protocol

structure Certificate (d : KDecoded) (p : Program) : Prop where
  desc : d.params[8]?.map (·.base) = some 2359296
  left : ∀ {pc : Nat} {g i}, d.body[pc]? = some (g,i) → remaining i → (sources i).isSome
  code : p.code = d.body.toArray
  ready : (spec 0 false).ready p d.body
  sync : broadcasts d p
  lanes : ∀ l ∈ description.crew.lanes,
    let t := (l.start.constants.lookup 0).getD 0
    (spec t l.inp.elected).verified p l.inp (entry t) 2048

theorem certificate {d : KDecoded} (h : decodeKernelText text = .ok d) : ∃ p, Certificate d p := by
  have test := FA4.of_decode verified h
  simp only [audit,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Option.any_eq_true] at test
  obtain ⟨⟨desc,active⟩,p,seen,⟨ok,sync⟩,lanes⟩ := test
  refine ⟨p,desc,?_,?_,ok,sync,lanes⟩
  · intro pc g i site right
    have want := active _ (List.mem_of_getElem? site)
    simpa only [right,Bool.not_true,Bool.false_or] using want
  simp only [Intervals.slice,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at seen
  obtain ⟨_,_,_,_,rfl⟩ := seen
  rfl

#print axioms certificate
#print axioms Intervals.responding
#print axioms Responses.inside
end Lachesis.FA4Clc.Proof.Out
