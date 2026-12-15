import Proofs.Kit.Barriers.Program.Participants
import Proofs.Kit.Barriers.Visits.Prologue
import Proofs.Kit.Barriers.Phase.Induction
import Front.Prog
import Proofs.Kit.Kit
import Proofs.Kit.Coherent

/-!
# From decoded instructions to checked schedules

The kernel supplies a control quotient, a lane partition with operand
interpretations, and branch sites directed by the path proof. A sample is
used to find a candidate. Check the candidate on all lanes and winners.
The four search limits are computational budgets, absent from the result.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Front

structure Budget where
  liveness : Nat
  discovery : Nat
  phases : Nat
  lane : Nat

structure Description (Q : Type) where
  sketch : Sketch Q
  control : Nat → Bool
  crew : Crew Q
  valid : ∀ w, (sketch.mode w).Valid

namespace Description

variable {Q : Type} [DecidableEq Q] (s : Description Q)

/-- Optional obligations on the very same generated rows and liveness proof. -/
def check (b : Budget) (d : KDecoded)
    (extra : Program → Schedule Q LocalWord Nat → List Q → Bool := fun _ _ _ => true) : Bool :=
  (compile s.control d.body b.liveness).any fun p =>
    match s.sketch.generate p b.discovery with
    | .error _ => false
    | .ok rows =>
      let g := s.sketch.graph rows
      broadcasts d p && s.sketch.complete rows && g.accept b.phases && s.crew.valid &&
        rows.all (fun row => row.2.all (fun e => e.1.all s.crew.fits)) &&
        extra p g (rows.map Prod.fst) && s.crew.lanes.all (fun l => l.accepts p g b.lane)

/-- Control coverage is relative to the input quotient. Lane coverage
is independent of the lane used to discover each row. -/
structure Evidence (d : KDecoded) (g : Schedule Q LocalWord Nat) : Prop where
  mode : g.mode = s.sketch.mode
  start : g.start = s.sketch.start
  controls : ∀ q, s.sketch.Reaches q → (g.out q).map Prod.snd = s.sketch.next q
  phases : ∃ fuel, g.accept fuel
  groups : s.crew.valid
  participants : ∀ q e, e ∈ g.out q → ∀ u ∈ e.1, s.crew.fits u
  lanes : ∃ fuel p, compile s.control d.body fuel = some p ∧ broadcasts d p ∧ ∀ l ∈ s.crew.lanes, l.Mirrors p g

private theorem fits_edge {rows : List (Q × List (EventList × Q))}
    (h : ∀ row ∈ rows, ∀ e ∈ row.2, ∀ u ∈ e.1, s.crew.fits u)
    (q : Q) (e : EventList × Q) (he : e ∈ (s.sketch.graph rows).out q) :
    ∀ u ∈ e.1, s.crew.fits u := by
  change e ∈ (rows.lookup q).getD [] at he
  induction rows with
  | nil => simp at he
  | cons row rows ih =>
    rcases row with ⟨x,es⟩
    by_cases hq : q = x
    · subst x
      exact h _ List.mem_cons_self e (by simpa using he)
    · exact ih (fun a ha => h _ (List.mem_cons_of_mem _ ha)) (by simpa [List.lookup,show (q == x) = false by simp [hq]] using he)

theorem selects {b : Budget} {d : KDecoded} {extra}
    (ok : s.check b d extra) :
    ∃ p rows, compile s.control d.body b.liveness = some p ∧
      s.sketch.generate p b.discovery = .ok rows ∧ broadcasts d p ∧
      extra p (s.sketch.graph rows) (rows.map Prod.fst) ∧ s.Evidence d (s.sketch.graph rows) := by
  unfold check at ok
  cases hp : compile s.control d.body b.liveness with
  | none => simp [hp] at ok
  | some p =>
    cases hg : s.sketch.generate p b.discovery with
    | error => simp [hp,hg] at ok
    | ok rows =>
      simp only [hp,Option.any,hg,Bool.and_eq_true,List.all_eq_true] at ok
      obtain ⟨⟨⟨⟨⟨⟨entry,controls⟩,phases⟩,groups⟩,fits⟩,custom⟩,lanes⟩ := ok
      exact ⟨p,rows,rfl,hg,entry,custom,rfl,rfl,s.sketch.exact_edges controls,⟨_,phases⟩,
        groups,s.fits_edge fits,_,p,hp,entry,fun l hl => Lane.mirrors (lanes l hl)⟩

theorem evidence {b : Budget} {d : KDecoded} (h : s.check b d) : ∃ g, s.Evidence d g := by
  obtain ⟨_,_,_,_,_,_,ready⟩ := s.selects h
  exact ⟨_,ready⟩

variable {s} {g : Schedule Q LocalWord Nat} {d : KDecoded}

theorem Evidence.valid (h : s.Evidence d g) (w : LocalWord) : (g.mode w).Valid := by
  rw [h.mode]
  exact s.valid w

theorem Evidence.certified (h : s.Evidence d g) {code} (path : g.Path g.start code) :
    ∃ T, List.map Stamp.toPacket T = code ∧ Stamp.Checked g.mode T ∧
      ∀ x ∈ T, s.crew.fits x.toPacket := by
  obtain ⟨_,ok⟩ := h.phases
  obtain ⟨T,he,hc⟩ := g.certified h.valid ok path
  refine ⟨T,he,hc,?_⟩
  suffices fits : ∀ q xs, g.Path q xs → ∀ u ∈ xs, s.crew.fits u from
    fun x hx => fits _ _ path _ (he ▸ List.mem_map_of_mem hx)
  intro q xs p
  induction p with
  | stop => simp
  | more edge _ ih =>
    intro u hu
    exact (List.mem_append.mp hu).elim (h.participants _ _ edge u) (ih u)

end Description

end Lachesis.Flow.Barriers

/-! ## Coherence from the decoded instruction domain -/

namespace Lachesis.Flow.Barriers.Description.Evidence

open Exec.Protocol Front

variable {Q : Type} [DecidableEq Q] {s : Description Q} {d : KDecoded}
  {g : Schedule Q LocalWord Nat} (h : s.Evidence d g)
include h

theorem supports {guard i} (mem : (guard,i) ∈ d.body) : ∃ u, uses i = some u := by
  obtain ⟨_,_,hp,_⟩ := h.lanes
  obtain ⟨info,hm⟩ := (program hp).2.2
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mem
  have hi := (mapM_getElem? hm).2 k
  rw [hk,Option.bind_some] at hi
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  have lt' : k < info.length := by rw [(mapM_getElem? hm).1]; exact lt
  exact ⟨_,hi.trans (List.getElem?_eq_getElem lt')⟩

theorem coherent {ℓ : KLaunch} {runs} {E : Type}
    {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) : ∀ e, ¬G.IsNc e := by
  apply he.coherent hr
  intro t guard k ds a mem
  obtain ⟨u,hu⟩ := h.supports (guard := guard) (i := .ldNc k ds a) mem
  cases hu

end Lachesis.Flow.Barriers.Description.Evidence
