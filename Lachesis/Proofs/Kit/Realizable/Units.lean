import Proofs.Kit.Kit

/-!
# Dependencies of a unit

Every copy names a read of its own unit. An MMA issues only operands
and a possible result. In particular no signal in it needs to precede
a result. These facts hold for each destination, including both sides
of a paired issue and all destinations of a multicast.
-/

namespace Lachesis.Realizable

open Front Lachesis.Real

variable {R L : Type} [DecidableEq R] {env : Env R L} {s t : TState R} {r : StepOut L}

set_option maxHeartbeats 1800000 in
theorem unit_facts (h : Valid env s r t) {bs} (hb : bs ∈ r.unit) :
    (∀ fp src, (⟨fp, .copy src⟩ : Access L Nat .unit) ∈ bs →
      ∃ fp' o v, bs[src]? = some ⟨fp', .read .weak (.feed o) v⟩) ∧
    (∀ d shape addr, Ev.issue (.mma d shape addr) ∈ r.own[0]?.getD [] → ∀ a ∈ bs, tier a ≤ 2) := by
  unfold Valid at h
  split at h
  swap
  · exact h.elim
  rename_i guard i line
  clear line
  replace h := post_of_step h
  rcases h with ⟨-,c,h⟩ | ⟨-,rfl,-⟩
  swap
  · cases hb
  cases i
  case cpBulk _ _ _ _ _ _ _ g =>
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨_,_,_,_,mb,_,h⟩ := h
    cases_type* And Exists
    subst_vars
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) bs hb
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hh
    cases_type* And Exists
    subst_vars
    refine ⟨?_,by cases mb <;> simp⟩
    intro fp src hcopy
    split_ifs at hcopy <;> simp at hcopy
    all_goals
      rcases hcopy with ⟨_,rfl⟩ | hc
      · exact ⟨_,_,_,rfl⟩
      subst_vars
      cases mb <;> cases g <;> simp [Option.mapM, Option.bind_eq_some_iff, Access.signal] at *
  case tryCancel | commit | tcCp | mma =>
    try (change _ × _ at c; obtain ⟨_,_⟩ := c)
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) bs hb
    try casesm* _ × _
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hh
    cases_type* And Exists
    subst_vars
    first
    | solve | simp [Access.signal]
    | refine ⟨?_,?_⟩
      · intro fp src hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨⟨⟨_,_⟩,_⟩,_,he⟩ := List.mem_map.mp hm
          cases he
        · split at hm <;> simp at hm
      · intro _ _ _ _ a ha
        rcases List.mem_append.mp ha with h | h
        · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp h
          exact Nat.zero_le _
        · split at h <;> simp at h
          subst a
          exact le_rfl
  case cpReduce =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at h
    cases_type* And Exists
    subst_vars
    simp at hb
    subst bs
    refine ⟨?_,by simp⟩
    intro fp src hcopy
    simp at hcopy
    obtain ⟨⟨_,_⟩,_,hh⟩ := mapM_mem (by assumption) _ hcopy
    simp at hh
    simp [Option.bind_eq_some_iff] at hh
  case cpAsync =>
    simp [Instr.step, Option.bind_eq_some_iff] at h
    cases_type* And Exists
    split_ifs at * <;> (try simp [Option.bind_eq_some_iff] at *) <;>
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp_all
  case mmaSync | bar | alloc | dealloc | relinquish =>
    obtain ⟨_,_⟩ := c
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    cases_type* Exists And
    have emp : r.unit = [] := by first | exact meetStep_unit (by assumption) | exact tcStep_unit (by assumption)
    simp [emp] at hb
  case trap => simp [Instr.step] at h
  case clcQuery _ _ _ fld =>
    cases fld <;> simp [Instr.step, Option.bind_eq_some_iff] at h <;>
      (try cases_type* And Exists) <;> (try subst_vars) <;> simp at hb
  case activemask =>
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, -, rfl, -⟩ := h
    simp at hb
  all_goals
    simp [Instr.step, loadStep, meetStep, meetEv, tcIssue, Instr.mask, full, Option.bind_eq_some_iff] at h
    (try split_ifs at h) <;> (try simp at h) <;> (try cases_type* And Exists) <;> (try subst_vars)
  all_goals simp at hb
  all_goals subst bs; simp [Access.signal]

theorem sourced (h : Valid env s r t) : r.Sourced :=
  fun _ hb _ _ _ hj => (unit_facts h hb).1 _ _ (List.mem_of_getElem? hj)

#print axioms unit_facts

end Lachesis.Realizable
