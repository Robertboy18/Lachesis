import Proofs.Kit.Matrix.Multiply

/-! # The unique destination of a single-CTA MMA -/

namespace Lachesis

theorem Mma.Record.write_index {L : Type} {x : Mma} {rd : List (List L × AsyncOperand)}
    {ds : List L} {r : StepOut L} {u j : Nat} {a : Access L Nat .unit}
    (h : x.Record rd ds r) (ha : (r.unit[u]?).bind (·[j]?) = some a) (hw : a.op.writes) :
    j = rd.length := by
  obtain ⟨_,hu,hj⟩ := Option.bind_eq_some_iff.mp ha
  rcases (h.at_unit hu hj).2 with ⟨_,_,_,-,rfl⟩ | ⟨hj,-⟩
  · contradiction
  · exact hj

#print axioms Mma.Record.write_index

end Lachesis
