import Proofs.FA4.Flow.Labels
import Proofs.FA4.Flow.Lse
import Proofs.FA4.Flow.Managed
import Proofs.FA4.Flow.Sync
import Proofs.FA4.Matrix.Protocol
import Proofs.FA4.Stats.Projection
import Proofs.FA4.Stats.Touch

/-!
# Classifying the actual records

For each executed step, read the barrier action and the other effects from the
same checked interval. A bulk transfer can contribute to both. No assumption on
the values returned by memory is needed beyond the inputs to the paths.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {f : Profile ℓ runs} {i : Nat} {r : StepOut Loc} {table : Census}

/-- The checked record for the part of the instruction not covered by its barrier action. -/
inductive Kind (d : KDecoded) (f : Profile ℓ runs) (t : Thread ℓ) (i : Nat) (r : StepOut Loc) : Prop where
  | parameter (h : Parameter d r)
  | sync (h : SyncOnly r)
  | alloc (hp : resource (f.pos t i).pc)
  | matrix (h : Matrix.Records ℓ t (f.wins t) (f.pos t i) r)
  | stage (h : Staging.Records ℓ d t (f.wins t) (f.pos t i) r)
  | stats (h : Stats.Records ℓ t (f.pos t i) r)
  | lse (h : SumStore ℓ d t (f.pos t i) r)
  | warp {s : Slice} {l : Log} {pc : Nat} {c : Call} {v v' : State}
      (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
      (hi : Meetings.inspect (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l)
      (hm : (pc,some c) ∈ l) (hp : f.pos t i = s.pos pc) (hpc : v.pc = pc)
      (h : Meetings.Record d t v c.tag r v')

private theorem no_signal {c : Call} {ρ : Valuation} (h : Matrix.handles c.tag = false) :
    Matrix.signal (c.eval ρ) = none := by
  obtain ⟨tag,args⟩ := c
  cases tag <;> first | contradiction | rfl

theorem Book.describe (h : Book (inspectAll table) d f) (hr : (runs t)[i]? = some r) :
    Records t.1 (role ℓ t.1 t.2 (f.wins t) (f.pos t i)) r ∧ Kind d f t i r := by
  obtain ⟨x,b,hp⟩ := h.pages t
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨s,l,pc,c,hs,hl,_,hm,he,hpc,hseen⟩ := hp.casesAt hi
  have hh := hl.labels
  have hd := h.input.decode
  have hc := h.input.contract
  have hv := x.step hr
  have hf := x.fault_free hi
  have hf' := h.nofault hr hv hseen
  have ha := Protocol.inspected hs (keys_range ℓ).1 hh.protocol hm
  rw [he]
  unfold role
  cases c with
  | none =>
    have hz := hseen.2 _ _ hv
    rw [hz,Option.isNone_iff_eq_none.mp ha]
    exact ⟨by simp [Records],.parameter (by simp [Parameter])⟩
  | some c =>
    change Seen _ _ (some (c.eval (s.word ℓ (loadedBase x) t.1))) at hseen
    simp only [Option.map_some, ne_eq, Option.some.injEq] at hf'
    cases ht : Protocol.handles c.tag with
    | true =>
      have hf'' := hf' (by intro e; rw [e] at ht; cases ht) (by intro e; rw [e] at ht; cases ht)
      have hz := (Protocol.protocol hd hc hs hh.protocol hm hf hseen ht).2 r _ hv hf''
      simp only [Protocol.check,ht,ite_true] at ha
      exact ⟨hz,.sync (sync_footprint hf hseen ha hv hf'' hz)⟩
    | false =>
      rw [Protocol.external_signal (ρ := s.word ℓ (loadedBase x) t.1) ha ht]
      cases mx : Matrix.handles c.tag with
      | true =>
        have hf'' := hf' (by intro e; rw [e] at mx; cases mx) (by intro e; rw [e] at mx; cases mx)
        refine ⟨Matrix.protocol hd hc hs hh.matrix hm hpc hf hseen mx hv hf'',?_⟩
        rcases (Matrix.cases hd hc hs hh.matrix hm hpc hf hseen mx).2 r _ hv hf'' with hz | hz
        · exact .matrix (he.symm ▸ hz)
        · exact .stage (he.symm ▸ hz)
      | false =>
        rw [no_signal mx]
        rcases dispatch_cases (hh.total hm) with hz | hz | hz | hz | hz | hz | hz
        · exact (Bool.false_ne_true (ht.symm.trans hz)).elim
        · exact (Bool.false_ne_true (mx.symm.trans hz)).elim
        · exact ⟨Meetings.protocol hd hc hseen hz hv,
            .warp hs hh.meetings hm he hpc (Meetings.record hseen hz hv)⟩
        · have hu := (Stats.step hd hc hs hh.stats hm hf hseen hz).2 r _ hv
          exact ⟨hu.protocol,.stats (he.symm ▸ hu)⟩
        · have hu : resource (f.pos t i).pc := by rw [he]; exact hz
          exact ⟨(managed_record (h.allocator allocation) hr hu).1,.alloc hu⟩
        · have hu := (simple_steps hd hc hf hseen (simple_ok hz _)).2 r _ hv
          exact ⟨Parameter.protocol hu _,.parameter hu⟩
        · have hu := (lse_step hd hc hl hm hf hseen hz).2 r _ hv
          exact ⟨hu.protocol,.lse (he.symm ▸ hu)⟩

theorem Book.protocol (h : Book (inspectAll table) d f) : Protocol.Trace d f :=
  ⟨fun ha => Protocol.prior (h.check Labels.protocol) (fun _ _ hi => hi) ha,
    fun hr => (h.describe hr).1⟩

end Lachesis.FA4.Cut
