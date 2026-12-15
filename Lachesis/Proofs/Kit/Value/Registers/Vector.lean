import Proofs.Kit.Value.Registers

/-! # A component of an ordinary vector store

Index the operand at the event's position in the vector. The source
comes from the input table, and the write retains its low bytes.
-/

namespace Lachesis.Flow.Origin

def stored (code : List Line) (t : Array Table) (i k bytes : Nat) (arg : Origin) : Bool :=
  match code[i]?, t[i]? with
  | some (none,.st _ _ n _ xs), some b => n == bytes && xs[k]?.any (fun s => read b i s == arg)
  | _, _ => false

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Tape e rs}
  {base i k bytes w : Nat} {code : List Line} {cut : Nat → Bool} {arg : Origin}
  {r : StepOut L} {ls : List L} {sem : Strength Wr}

theorem Segment.store (h : Segment x base code)
    (hc : stored code (tables cut code) i k bytes arg)
    (hr : rs[base+i]? = some r)
    (hw : r.own[0]?.bind (·[k]?) = some (.acc ⟨ls,.write sem w⟩)) :
    ∃ y, Gives x base arg y ∧ w = y % 2^(8*bytes) := by
  unfold stored at hc
  split at hc
  · rename_i s sp n a xs b hl hb
    obtain ⟨b',hb',ht⟩ := h.inputs cut (List.getElem?_eq_some_iff.mp hl).1.le
    cases hb'.symm.trans hb
    obtain ⟨⟨⟩,hs⟩ := took (h.line hl) rfl (x.step hr).fault (x.step hr)
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at hs
    obtain ⟨_,_,locs,_,vs,he,rfl,-⟩ := hs
    simp only [List.getElem?_cons_zero,Option.bind_some,List.getElem?_map] at hw
    obtain ⟨⟨_,v⟩,hv,eq⟩ := Option.map_eq_some_iff.mp hw
    cases eq
    obtain ⟨hk',he'⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_zip_eq_some.mp hv).2
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hne,hh⟩ := hc
    cases beq_iff_eq.mp hne
    have ha : (xs.map (read b i))[k]? = some arg := by
      rw [List.getElem?_map,Option.map_eq_some_iff]
      simpa only [Option.any_eq_true,beq_iff_eq] using hh
    obtain ⟨hk,ha⟩ := List.getElem?_eq_some_iff.mp ha
    refine ⟨v,?_,rfl⟩
    dsimp only at he'
    rw [← ha,← he']
    exact (ht.reads he).get hk hk'
  · contradiction

#print axioms Segment.store

end Lachesis.Flow.Origin
