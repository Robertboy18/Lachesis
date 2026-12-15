import Proofs.Kit.StepFacts
import Proofs.Kit.Events

/-!
# Kernel proofs: the units of runs

What `Real.lean`'s execution reads of a record that starts units. `Prog.evAt` names a unit's event by its position
(`unitAt`, its unit arm), its issue by its record's `u`th event of stage 0 and a copy's source by its position in its
unit; an execution of the runs (`Prog.Executes`) has an event of each name, so those names must be the runs' events.
A record whose every unit's issue and every copy's source is its own event is `Rec.Closed`: its issues come first, one
per unit (`Rec.IssueAlone`, `StepFacts.lean`), and each copy copies a read of its own unit (`Rec.Sourced`). A record
that starts no unit is closed (`Rec.Closed.of_nil`); a kernel shows its others closed by their shape.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

variable {L : Type}

/-- Event `j` of unit `u` of record `i` of thread `t`, if the runs have it (`Prog.evAt`'s unit arm). -/
def unitAt {Th : Type} (runs : Th → List (StepOut L)) (t : Th) (i u j : Nat) : Option (Access L Nat .unit) :=
  ((runs t)[i]?).bind fun r => (r.unit[u]?).bind (·[j]?)

/-- A record each of whose copies copies a read of its own unit. -/
def StepOut.Sourced (r : StepOut L) : Prop :=
  ∀ bs ∈ r.unit, ∀ (j : Nat) (fp : List L) (s : Nat), bs[j]? = some ⟨fp, .copy s⟩ →
    ∃ fp' o v, bs[s]? = some ⟨fp', .read .weak (.feed o) v⟩

/-- **A closed record**: every event its units' events name is its own, a unit's issue (`StepOut.IssueAlone`) and a copy's
source (`StepOut.Sourced`). -/
def StepOut.Closed (r : StepOut L) : Prop := r.IssueAlone ∧ r.Sourced

/-- A record that starts no unit is closed. -/
theorem StepOut.Closed.of_nil {r : StepOut L} (h : r.unit = []) : r.Closed :=
  ⟨fun hu => absurd h hu, fun bs hb => by rw [h] at hb; simp at hb⟩

variable {Th : Type} {runs : Th → List (StepOut L)}

/-- **A unit's issue is an event of the runs**, its record's `u`th of stage 0, where its record is closed. -/
theorem StepOut.Closed.issue (hc : ∀ t, ∀ r ∈ runs t, r.Closed) {t : Th} {i u j : Nat} (h : (unitAt runs t i u j).isSome) :
    ∃ c, ownAt runs t i 0 u = some (.issue c) := by
  simp only [unitAt, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
  obtain ⟨b, r, hr, bs, hbs, -⟩ := h
  obtain ⟨c, rest, hown⟩ := (hc t r (List.mem_of_getElem? hr)).1 (List.ne_nil_of_mem (List.mem_of_getElem? hbs))
  have hu := (List.getElem?_eq_some_iff.1 hbs).1
  exact ⟨c, by simp [ownAt, hr, hown, hu]⟩

/-- **A copy's source is a read of its unit**, where its record is closed. -/
theorem StepOut.Closed.source (hc : ∀ t, ∀ r ∈ runs t, r.Closed) {t : Th} {i u j s : Nat} {fp : List L}
    (h : unitAt runs t i u j = some ⟨fp, .copy s⟩) :
    ∃ fp' o v, unitAt runs t i u s = some ⟨fp', .read .weak (.feed o) v⟩ := by
  simp only [unitAt, Option.bind_eq_some_iff] at h
  obtain ⟨r, hr, bs, hbs, hj⟩ := h
  obtain ⟨fp', o, v, hs⟩ := (hc t r (List.mem_of_getElem? hr)).2 bs (List.mem_of_getElem? hbs) j fp s hj
  exact ⟨fp', o, v, by simp [unitAt, hr, hbs, hs]⟩

end Lachesis
