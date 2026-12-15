import Proofs.Kit.Realizable.Units
import Proofs.Kit.Realizable.Batch
import Proofs.Kit.Realizable.Domain

/-!
# From bounded safety to one realization of every launch

Maximize the sum of lengths of whole runs. Thus an instruction with no events
counts, but an unreturned wait never buys a use of Safe's bound. Only at a
maximum do we expose the first failing wait of each live thread. The one
execution needed there is an execution of the done events.

This file gives the finite maximum and the joint invariants on prefixes and cuts.
-/

namespace Lachesis.Realizable

open Front Exec List

section Maximum

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta]
  [DecidableEq Clu] [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L]
  {P : Prog Th Cta Clu L R}

/-- At a whole, admitted prefix, absence of undefined behavior supplies a
choice. The returned values need not yet agree with the last writes. -/
theorem enabled (hu : ¬P.Undefined) {rs : Th → List (StepOut L)} (hr : P.Runs rs)
    {E : Type} {G : Exec (ids Th Cta Clu L) E} (hx : P.Executes rs G) (ha : G.Admitted)
    {t : Th} {s : TState R} (h : Run (P.env t) (P.env t).start (rs t) s)
    (live : ¬Exited (P.env t) s) : ∃ r s', Valid (P.env t) s r s' := by
  by_contra hn
  exact hu ⟨rs, hr, ⟨t, s, h, live, fun r s' hv => hn ⟨r,s',hv⟩⟩, E, G, hx, ha⟩

omit [DecidableEq Th] [DecidableEq L] [Inhabited L] in
/-- Any bounded nonempty class of runs has a longest member.
Only the number of threads must be finite. Locations and choices can be infinite. -/
theorem longest [Fintype Th] {A : Type} (rs : A → Th → List (StepOut L))
    (a₀ : A) (bounded : ∃ n, ∀ a t, (rs a t).length ≤ n) :
    ∃ a, ∀ b, (∑ t, (rs b t).length) ≤ ∑ t, (rs a t).length := by
  classical
  obtain ⟨n, hn⟩ := bounded
  let size (a : A) := ∑ t, (rs a t).length
  let bound := ∑ _ : Th, n
  have le (a : A) : size a ≤ bound := Finset.sum_le_sum (fun t _ => hn a t)
  let p (k : Nat) := ∃ a, size a = k
  obtain ⟨a,ha⟩ := Nat.findGreatest_spec (P := p) (le a₀) ⟨a₀,rfl⟩
  refine ⟨a, fun b => ?_⟩
  change size b ≤ size a
  rw [ha]
  exact Nat.le_findGreatest (le b) ⟨b,rfl⟩

end Maximum

open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded}

open Lachesis.Real

/-- A prefix retains the actual Run derivations, their endpoints and the
key of each issue or thread event. Caller chooses the response to try_cancel. -/
structure Prefix (ℓ : KLaunch) (d : KDecoded) where
  rs : Th ℓ → List (StepOut Loc)
  s : Th ℓ → TState Reg
  run : ∀ t, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (rs t) (s t)
  met : (ℓ.prog d).Met rs
  failed : ∀ t i j r, ownAt rs t i 0 j = some (.issue (.tryCancel r)) → r = 0
  key : Th ℓ → Nat → Nat → Nat → Nat
  mono : Mono rs key

/-- The two input obligations shared by full and restricted admission.
They concern values, so setting sc has no effect on them. -/
structure Answers {I : Ids} {E : Type} (G : Exec I E) : Prop where
  waits : G.WaitsSatisfied
  reads : ∀ r, G.Reads r → ¬G.IsInit r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)

/-- Instantiate the SC order allowed by Ranked. -/
def byRank {I : Ids} {E : Type} (G : Exec I E) (ρ : E → Nat) : Exec I E :=
  { G with sc := fun a b => G.ScFence a ∧ G.ScFence b ∧ ρ a < ρ b }

theorem run_valid {R L : Type} [DecidableEq R] {env : Env R L}
    {s t : TState R} {rs : List (StepOut L)} (h : Run env s rs t) {r} (hr : r ∈ rs) :
    ∃ x y, Valid env x r y := by
  induction rs generalizing s with
  | nil => cases hr
  | cons b bs ih =>
    obtain ⟨_,h,h'⟩ := h
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_,_,h⟩
    · exact ih h' hr

theorem closed {R L : Type} [DecidableEq R] {env : Env R L} :
    ∀ {s t : TState R} {rs}, Run env s rs t → ∀ r ∈ rs, r.Closed := by
  intro s t rs h r hr
  obtain ⟨_,_,hv⟩ := run_valid h hr
  exact ⟨hv.issueAlone,sourced hv⟩

namespace Prefix

variable (p : Prefix ℓ d)

noncomputable def rank (e : Node p.rs) := keyRank p.rs p.key Finish.ord e.1
noncomputable def full := Real.X (ℓ.prog d) p.rs p.rank

theorem runs : (ℓ.prog d).Runs p.rs := by
  have hz : (ℓ.prog d).answer 0 = some none := rfl
  refine ⟨fun t => ⟨_,p.run t⟩, p.met, fun t i j r h => ?_, ?_⟩
  · rw [p.failed _ _ _ _ h,hz]; rfl
  · rintro t i c ⟨r,j,h,hc⟩
    rw [p.failed _ _ _ _ h,hz] at hc
    cases hc

theorem executes : (ℓ.prog d).Executes p.rs p.full :=
  Real.executes (fun t => closed (p.run t)) p.rank

end Prefix

/-- A scan keeps exactly the footprint and value of the last write at each location. -/
abbrev Mem := Loc → List Loc × Val

/-- The recorded pair comes from the highest-ranked write among the selected events. -/
def Snapshot {T E : Type} [DecidableEq T] (G : Exec (ids T Nat Nat Loc) E)
    (ρ : E → Nat) (D : E → Prop) (M : Mem) : Prop :=
  ∀ l, ∃ w, D w ∧ G.Writes w ∧ G.In w l ∧ (G.fp w, G.wv w) = M l ∧
    ∀ z, D z → G.Writes z → G.In z l → z = w ∨ ρ z < ρ w

def Cut.Credit (ℓ : KLaunch) (M : Mem) :=
  ∀ c b, ∃ s, (M (.bar c b)).2 = .bar s ∧ s.arrived % 32 = 0 ∧
    (s.arrived = 0 ∨ s.arrived < Batch.target (32 * ((ℓ.nthreads + 31) / 32)) s.count)

/-- The whole records over which the maximum is taken. A successful
meeting advances every participant's clocks together. At CTA words each
whole warp has contributed 32 or the phase has reset. -/
structure Cut (ℓ : KLaunch) (d : KDecoded) extends Prefix ℓ d where
  ok : Answers toPrefix.full
  clocks : ∀ t u, t.1 = u.1 → t.2.val / 32 = u.2.val / 32 →
    (s t).meets = (s u).meets ∧ (s t).clu = (s u).clu
  fresh : ∀ t n, (s t).meets ≤ n → ∀ e,
    toPrefix.full.In e (((ℓ.prog d).env t).meet n) → toPrefix.full.IsInit e
  memory : Mem
  snapshot : Snapshot toPrefix.full toPrefix.rank (fun _ => True) memory
  credit : Cut.Credit ℓ memory

/-- A guarded-off line, or an active instruction that never has to wait
for another thread to finish this record. This includes all unit work
outside a rendezvous. Reads, atomics and one-shot tests all fit. -/
def independent (i : Instr Reg) : Bool :=
  i.mask.isNone && match i with
    | .waitLoop .. | .spin .. | .casSpin .. => false
    | _ => true

end Lachesis.Realizable
