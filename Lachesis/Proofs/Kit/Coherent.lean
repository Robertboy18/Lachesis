import Proofs.Kit.Events
import Proofs.Kit.StepFacts

/-!
# The only source of non-coherent reads

The property depends only on the decoded body. In particular it holds before using any memory order and in the presence of failed meetings.
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R]

private def StepOut.Coherent (r : StepOut L) : Prop :=
  ∀ st ∈ r.own, ∀ fp v, Ev.acc ⟨fp, .nc v⟩ ∉ st

omit [DecidableEq R] in
private theorem meet_coherent {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {ord : Bool} {mt : Meet}
    {rest : List (List (Ev L))} {t : Option (TState R)} {ok : Bool} {r : StepOut L} {s' : TState R}
    (hr : ∀ st ∈ rest, ∀ fp v, Ev.acc ⟨fp, .nc v⟩ ∉ st)
    (h : meetStep env s i x ord mt rest t ok = some (r, s')) : r.Coherent := by
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, h⟩ := h
  split at h <;> cases h <;> simp [StepOut.Coherent, syncEvs, meetEv]
  exact hr

omit [DecidableEq R] in
private theorem tc_coherent {env : Env R L} {s : TState R} {i : Instr R} {x : Nat} {mt : Meet}
    {rest : Unit → Option (List (List (Ev L)))} {after : List (List (Ev L))} {r : StepOut L} {s' : TState R}
    (hr : ∀ l, rest () = some l → ∀ st ∈ l, ∀ fp v, Ev.acc ⟨fp, .nc v⟩ ∉ st)
    (ha : ∀ st ∈ after, ∀ fp v, Ev.acc ⟨fp, .nc v⟩ ∉ st)
    (h : tcStep env s i x mt rest after = some (r, s')) : r.Coherent := by
  unfold tcStep at h
  dsimp only at h
  split at h
  · cases hre : rest () with
    | none => simp [hre] at h
    | some l =>
      rw [hre] at h
      refine meet_coherent ?_ h
      intro st hst
      rcases List.mem_append.1 hst with hst | hst
      · exact hr l hre st hst
      · exact ha st hst
  · refine meet_coherent ?_ h
    intro st hst
    exact ha st (by simpa using hst)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
private theorem coherent_of_step {env : Env R L} {s : TState R} {i : Instr R} {c : Choice i}
    {r : StepOut L} {s' : TState R} (hi : ∀ k ds a, i ≠ .ldNc k ds a)
    (h : Instr.step env s i c = some (r, s')) : r.Coherent := by
  cases i
  case ldNc k ds a => exact absurd rfl (hi k ds a)
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp [StepOut.Coherent]
  case trap => simp [Instr.step] at h
  case mmaSync =>
    obtain ⟨_, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine meet_coherent ?_ (by assumption)
    simp
  case bar =>
    obtain ⟨_, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine meet_coherent ?_ (by assumption)
    simp [barEvs]
  case alloc =>
    obtain ⟨_, _, _, _, _, _, _, blk⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_coherent (fun l hl => ?_) ?_ (by assumption)
    · split at hl <;> simp [Option.bind_eq_some_iff] at hl <;> (try cases_type* And Exists) <;> (try subst_vars) <;>
        cases blk <;> simp <;> intro st hst fp v hx <;> cases_type* Or Exists And <;> subst_vars <;> simp at hx
    · simp
  case dealloc =>
    obtain ⟨_, _, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_coherent (fun l hl => ?_) ?_ (by assumption)
    · simp [Option.bind_eq_some_iff] at hl
      (try cases_type* And Exists); (try subst_vars); simp
    · intro st hst; obtain ⟨_, rfl⟩ := Env.mem_peerWait hst; simp
  case relinquish =>
    obtain ⟨_, _⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    refine tc_coherent (fun l hl => ?_) ?_ (by assumption)
    · cases hl; simp
    · intro st hst; obtain ⟨_, rfl⟩ := Env.mem_peerWait hst; simp
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    (try split_ifs at *) <;> (try simp [Option.bind_eq_some_iff] at *) <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.Coherent]
  case cpBulk _ _ _ _ _ mb _ _ =>
    cases mb <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.Coherent]
  case cpArrive inc _ =>
    cases inc <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;> (try cases_type* And Exists) <;>
      (try subst_vars) <;> simp [StepOut.Coherent]
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;>
      (try simp at *) <;> (try cases_type* And Exists) <;> (try subst_vars) <;> simp [StepOut.Coherent]
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try cases_type* And Exists); (try split_ifs at *) <;> (try simp only [Prod.mk.injEq] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars)
  all_goals (try split) <;> simp [StepOut.Coherent, syncEvs, meetEv]

private theorem Valid.coherent {env : Env R L} {s : TState R} {r : StepOut L} {s' : TState R}
    (h : Valid env s r s') (hn : ∀ g k ds a, (g, Instr.ldNc k ds a) ∉ env.code) : r.Coherent := by
  unfold Valid at h
  split at h
  · rename_i g i hget
    obtain ⟨c, h⟩ := h
    simp only [step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, h⟩ := h
    split at h
    · exact coherent_of_step (fun k ds a he => hn g k ds a (he ▸ List.mem_of_getElem? hget)) h
    · cases h
      simp [StepOut.Coherent]
  · exact h.elim

private theorem Run.coherent {env : Env R L} (hn : ∀ g k ds a, (g, Instr.ldNc k ds a) ∉ env.code) :
    ∀ {s : TState R} {rs : List (StepOut L)} {s' : TState R}, Run env s rs s' → ∀ r ∈ rs, r.Coherent
  | _, [], _, _, _, hr => by cases hr
  | _, _ :: _, _, ⟨_, hv, h⟩, r, hr => by
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hv.coherent hn
    · exact Run.coherent hn h r hr

theorem Prog.Executes.coherent {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
    [DecidableEq L] [Inhabited Cta] [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R}
    {runs : Th → List (StepOut L)} {E : Type} {G : Exec (ids Th Cta Clu L) E} (he : P.Executes runs G)
    (hr : P.Runs runs) (hn : ∀ t g k ds a, (g, Instr.ldNc k ds a) ∉ (P.env t).code) (e : E) : ¬G.IsNc e := by
  rintro ⟨t, q, k, fp, v, h⟩
  obtain ⟨name, _, _, ev, _⟩ := he
  obtain ⟨i, j, -, -, hx⟩ := Prog.own_name ev h
  simp only [ownAt, Option.bind_eq_some_iff] at hx
  obtain ⟨r, hri, st, hk, hj⟩ := hx
  obtain ⟨s, hs⟩ := hr.1 t
  exact hs.coherent (hn t) r (List.mem_of_getElem? hri) st (List.mem_of_getElem? hk) fp v (List.mem_of_getElem? hj)

end Lachesis
