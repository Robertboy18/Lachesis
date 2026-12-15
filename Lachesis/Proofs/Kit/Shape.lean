import Proofs.Kit.Events

/-!
# Kernel proofs: what each event of a run is, said once (`EvShape`, `RecShape`)

A kernel says what each event of its runs is by its position, its thread, record, stage and index (`EvShape Q runs`),
the shapes of two accesses at one stage fixing one index. Every event of an execution of the runs (`Prog.ExecutesUpTo`,
so a hang's execution of its done events too) is then an initial value or a thread's event of its shape
(`EvShape.ev_cases`, `EvShape.own`), and two accesses at one stage of a record are one event (`EvShape.acc_unique`).
Where a kernel says which record each thread holds at each position, `S t i r`, or, at the end of a run stopped at a
failed meeting, `B t i r` (`RecShape S B runs`), every record before an event of its thread has shape `S`
(`RecShape.before_ev`), so a step's earlier records need no lemma of their own, and the event at a stage of such a
record is one (`Prog.Executes.own_of`); which event stands at a stage and index of a record written out is `simp` with
`Rec.own_one` and `Rec.own_two`.
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-! ## The events of one record -/

namespace StepOut

@[simp] theorem own_one {L : Type} (y : Ev L) (k j : Nat) (x : Ev L) :
    (([[y]] : List (List (Ev L)))[k]?).bind (·[j]?) = some x ↔ k = 0 ∧ j = 0 ∧ x = y := by
  rcases k with _ | _ | k <;> rcases j with _ | _ | j <;> simp [eq_comm]

@[simp] theorem own_two {L : Type} (y z : Ev L) (k j : Nat) (x : Ev L) :
    (([[y], [z]] : List (List (Ev L)))[k]?).bind (·[j]?) = some x ↔
      (k = 0 ∧ j = 0 ∧ x = y) ∨ (k = 1 ∧ j = 0 ∧ x = z) := by
  rcases k with _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [eq_comm]

end StepOut

/-! ## An execution's thread events, by record -/

section Executes

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}
  {E : Type} {X : Exec (ids Th Cta Clu L) E}

/-- **A thread event's record**: `X.ev e = .own t r' k x` is event `j` of stage `k` of the thread's record `i`. -/
theorem Prog.ExecutesUpTo.own_at (hx : P.ExecutesUpTo runs X) {e : E} {t : Th} {r' : Th × Nat} {k : Nat} {x : Ev L}
    (he : X.ev e = .own t r' k x) :
    ∃ (i j : Nat) (r : StepOut L), r' = (t, i) ∧ (runs t)[i]? = some r ∧ (r.own[k]?).bind (·[j]?) = some x := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  obtain ⟨i, j, hr', -, hown⟩ := Prog.own_name hn he
  obtain ⟨r, hr, hev⟩ := Option.bind_eq_some_iff.1 hown
  exact ⟨i, j, r, hr', hr, hev⟩

/-- A thread event's record is one of its thread's. -/
theorem Prog.ExecutesUpTo.own_lt (hx : P.ExecutesUpTo runs X) {e : E} {t : Th} {i k : Nat} {x : Ev L}
    (he : X.ev e = .own t (t, i) k x) : i < (runs t).length := by
  obtain ⟨i', -, r, h, hr, -⟩ := hx.own_at he
  obtain ⟨-, h⟩ := Prod.mk.inj h
  subst h
  exact (List.getElem?_eq_some_iff.1 hr).1

/-- **The event at a stage of a record**, in an execution of the runs. -/
theorem Prog.Executes.own_of (hx : P.Executes runs X) {t : Th} {i k j : Nat} {r : StepOut L} {x : Ev L}
    (hr : (runs t)[i]? = some r) (hev : (r.own[k]?).bind (·[j]?) = some x) : ∃ e, X.ev e = .own t (t, i) k x :=
  hx.own_event (by rw [ownAt, hr, Option.bind_some, hev])

end Executes

/-! ## A kernel's records by position (`RecShape`) -/

/-- **A kernel's records by position**: every record `(runs t)[i]? = some r` has shape `S t i r`, or stands last in its
run and has shape `B t i r` (a failed meeting, after which no step is valid). -/
def RecShape {Th L : Type} (S B : Th → Nat → StepOut L → Prop) (runs : Th → List (StepOut L)) : Prop :=
  ∀ t i r, (runs t)[i]? = some r → S t i r ∨ (i + 1 = (runs t).length ∧ B t i r)

namespace RecShape

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {S B : Th → Nat → StepOut L → Prop}
  {runs : Th → List (StepOut L)} {E : Type} {X : Exec (ids Th Cta Clu L) E}

/-- Records of shapes starting no unit start none. -/
theorem units (hS : RecShape S B runs) (hs : ∀ t i r, S t i r → r.unit = []) (hb : ∀ t i r, B t i r → r.unit = [])
    (t : Th) (i : Nat) (r : StepOut L) (hr : (runs t)[i]? = some r) : r.unit = [] :=
  (hS t i r hr).elim (hs t i r) fun h => hb t i r h.2

/-- **Every record before an event of its thread** has shape `S`. -/
theorem before_ev (hS : RecShape S B runs) (hx : P.ExecutesUpTo runs X) {e : E} {t : Th} {i i' k : Nat} {y : Ev L}
    (he : X.ev e = .own t (t, i') k y) (hlt : i < i') : ∃ r, (runs t)[i]? = some r ∧ S t i r := by
  obtain ⟨i'', -, r', h, hr', -⟩ := hx.own_at he
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  have hlen := (List.getElem?_eq_some_iff.1 hr').1
  obtain ⟨r, hr⟩ : ∃ r, (runs t)[i]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  exact ⟨r, hr, (hS t i r hr).resolve_right fun ⟨h, _⟩ => by omega⟩

end RecShape

/-! ## A kernel's events by position (`EvShape`) -/

/-- **A kernel's events by position**: every event of the runs has shape `Q` at its thread, record, stage and index,
and the shapes of two accesses at one stage of a record fix one index. -/
structure EvShape {Th L : Type} (Q : Th → Nat → Nat → Nat → Ev L → Prop) (runs : Th → List (StepOut L)) : Prop where
  shape : ∀ t i k j x, ownAt runs t i k j = some x → Q t i k j x
  index : ∀ {t i k j j' a a'}, Q t i k j (.acc a) → Q t i k j' (.acc a') → j = j'

namespace EvShape

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {Q : Th → Nat → Nat → Nat → Ev L → Prop}
  {runs : Th → List (StepOut L)} {E : Type} {X : Exec (ids Th Cta Clu L) E}

/-- **What an event is**, where no record starts a unit: an initial value, or a thread's event of its shape. -/
theorem ev_cases (hQ : EvShape Q runs) (hx : P.ExecutesUpTo runs X)
    (hu : ∀ (t : Th) (i : Nat) (r : StepOut L), (runs t)[i]? = some r → r.unit = []) (e : E) :
    (∃ l, X.ev e = .init l (P.init l)) ∨
      ∃ (t : Th) (i k j : Nat) (x : Ev L), X.ev e = .own t (t, i) k x ∧ Q t i k j x := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  rcases Prog.name_cases hn hu e with ⟨l, -, h⟩ | ⟨t, i, k, j, x, -, hown, h⟩
  · exact .inl ⟨l, h⟩
  · exact .inr ⟨t, i, k, j, x, h, hQ.shape t i k j x hown⟩

/-- **A thread event's record and shape.** -/
theorem own (hQ : EvShape Q runs) (hx : P.ExecutesUpTo runs X) {e : E} {t : Th} {r : Th × Nat} {k : Nat} {x : Ev L}
    (he : X.ev e = .own t r k x) : ∃ i j, r = (t, i) ∧ Q t i k j x := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  obtain ⟨i, j, h, -, hown⟩ := Prog.own_name hn he
  exact ⟨i, j, h, hQ.shape _ _ _ _ _ hown⟩

/-- **One event per index**: two events of a thread at one stage of one record whose shapes fix one index are one. -/
theorem eq_of (hQ : EvShape Q runs) (hx : P.ExecutesUpTo runs X) {e e' : E} {t : Th} {i k : Nat} {x x' : Ev L}
    (he : X.ev e = .own t (t, i) k x) (he' : X.ev e' = .own t (t, i) k x')
    (hj : ∀ {j j'}, Q t i k j x → Q t i k j' x' → j = j') : e = e' := by
  obtain ⟨name, hinj, -, hn, -⟩ := hx
  obtain ⟨n, j, h, hnm, hown⟩ := Prog.own_name hn he
  obtain ⟨n', j', h', hnm', hown'⟩ := Prog.own_name hn he'
  obtain ⟨-, h⟩ := Prod.mk.inj h
  obtain ⟨-, h'⟩ := Prod.mk.inj h'
  subst h h'
  obtain rfl := hj (hQ.shape _ _ _ _ _ hown) (hQ.shape _ _ _ _ _ hown')
  exact hinj (hnm.trans hnm'.symm)

/-- **One access per stage**: two accesses of a thread at one stage of one record are one event. -/
theorem acc_unique (hQ : EvShape Q runs) (hx : P.ExecutesUpTo runs X) {e e' : E} {t : Th} {i k : Nat}
    {a a' : Access L Empty .thread} (he : X.ev e = .own t (t, i) k (.acc a))
    (he' : X.ev e' = .own t (t, i) k (.acc a')) : e = e' :=
  hQ.eq_of hx he he' hQ.index

end EvShape

end Lachesis
