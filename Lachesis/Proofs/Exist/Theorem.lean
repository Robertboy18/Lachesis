import Proofs.Exist.Exhaust

/-!
# A safe program has a complete serial run

At a whole prefix, try a step of each live thread. If no step can
return by itself, collect the polls, warp meetings and CTA barriers.
They can return in groups, expose a fault, or give a single stopped
execution in which every live thread waits.

A stop cut counts the waiting records too. Each thread can contribute
at most one of these beyond a prefix with an admitted execution, so
safety gives a bound. A largest cut is final. A unit overwriting a
counter or allocator would give an invalid execution. Safety excludes
this and the hang, leaving only a complete run.

The hypotheses on the launch and the individual instructions are in
`Fit`. For decoded launches, `fit_of_tiled` supplies them from the
launch geometry, barrier counts, tensor maps and poll addresses.

A caller can keep an invariant of the prefixes, for instance a register
tape with consistent choices for approximate instructions. Keep the
actual wave of new records through both growth and a joint stop.
-/

namespace Lachesis.Exist

open Realizable (enabled)

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R}

/-- For an independent line we may choose any legal replay that keeps
the invariant. Once every live line is dependent, a returning group
or the final stalled wave must also keep it. -/
structure Invariant (Q : Prefix P → Prop) : Prop where
  single : ∀ a : Cut P, Q a.toPrefix → ∀ t g i,
    (P.env t).code[(a.s t).pc]? = some (g,i) →
    (g.eval (P.env t) (a.s t) = some false ∨ independent i) →
    ∀ r z, Valid (P.env t) (a.s t) r z →
      ∃ w : Wave a, w.group.Nonempty ∧ Whole w.extended ∧ Q w.extended
  group : ∀ a : Cut P, Q a.toPrefix →
    (∀ t g i, (P.env t).code[(a.s t).pc]? = some (g,i) → independent i = false) →
    ∀ w : Wave a, Q w.extended

variable {Q : Prefix P → Prop}

theorem Invariant.grow (keep : Invariant Q) (s : StopCut P) (holds : Q s.prefix) (live : ¬s.Final) :
    (∃ s' : StopCut P, s.weight < s'.weight ∧ Q s'.prefix) ∨ P.Undefined := by
  classical
  cases s with
  | joint _ _ _ _ => exact (live trivial).elim
  | whole p served =>
    obtain ⟨open_,clean⟩ := not_or.mp live
    obtain ⟨a,rfl⟩ := served.resume (not_not.mp clean)
    by_cases hu : P.Undefined
    · exact .inr hu
    left
    have lt {p : Prefix P} (pre : ∀ t, a.rs t <+: p.rs t)
        (more : ∃ t, (a.rs t).length < (p.rs t).length) :
        ∑ t, (a.rs t).length < ∑ t, (p.rs t).length := by
      obtain ⟨t,ht⟩ := more
      exact Finset.sum_lt_sum (fun j _ => (pre j).length_le) ⟨t,Finset.mem_univ _,ht⟩
    by_cases no : ∃ w : Wave a, w.group.Nonempty ∧ Whole w.extended ∧ Q w.extended
    · obtain ⟨w,ne,whole,hq⟩ := no
      exact ⟨.whole w.extended whole,lt (p := w.extended) w.prefixes (w.longer ne),hq⟩
    obtain ⟨hr,_,_,hx,ha⟩ := a.sound a.ok
    have choices := fun u => enabled hu hr hx ha (a.run u)
    have active : ∀ u g i, (P.env u).code[(a.s u).pc]? = some (g,i) →
        g.eval (P.env u) (a.s u) = some true ∧ independent i = false := by
      intro u g i line
      obtain ⟨r,z,hv⟩ := choices u (by unfold Exited; rw [line]; simp)
      have notOrd : ¬(g.eval (P.env u) (a.s u) = some false ∨ independent i) :=
        fun h => no (keep.single a holds u g i line h r z hv)
      unfold Valid at hv
      rw [line] at hv
      rcases post_of_step hv with ⟨on_,_⟩ | ⟨off,_⟩
      · exact ⟨on_,Bool.eq_false_iff.mpr fun h => notOrd (.inr h)⟩
      · exact (notOrd (.inl off)).elim
    have group := keep.group a holds fun t g i line => (active t g i line).2
    have none : ¬Grows a := fun ⟨w,ne,whole⟩ => no ⟨w,ne,whole,group w⟩
    rcases waiting a.fit a none choices active (not_forall.mp open_) with
      ⟨p,ok,u,live',fault⟩ | ⟨w,done⟩
    · obtain ⟨hr,_,_,hx,ha⟩ := p.sound ok
      obtain ⟨r,s,hv⟩ := enabled hu hr hx ha (p.run u) live'
      unfold Valid at hv
      split at hv
      · obtain ⟨_,h⟩ := hv
        simp [step,fault] at h
      · exact hv.elim
    · exact ⟨.joint a w.extended w.stop done,lt done.prior done.more,group w⟩

/-- Take the maximum only over cuts with the required history. -/
theorem Invariant.maximal (keep : Invariant Q) (s₀ : StopCut P) (start : Q s₀.prefix)
    (hu : ¬P.Undefined) (bound : ∃ n, ∀ s : StopCut P, s.weight ≤ n) :
    ∃ s : StopCut P, Q s.prefix ∧ s.Final := by
  classical
  obtain ⟨n,le⟩ := bound
  let f (k : Nat) := ∃ s : StopCut P, Q s.prefix ∧ s.weight = k
  obtain ⟨s,hq,hs⟩ := Nat.findGreatest_spec (P := f) (le s₀) ⟨s₀,start,rfl⟩
  refine ⟨s,hq,?_⟩
  by_contra live
  obtain ⟨u,gt,h⟩ := (keep.grow s hq live).resolve_right hu
  rw [hs] at gt
  exact (not_lt_of_ge (Nat.le_findGreatest (le u) ⟨u,h,rfl⟩)) gt

/-- The invariant is available on the very prefix whose execution is
admitted, with the terminal state of each thread. -/
theorem Invariant.complete (keep : Invariant Q) (fit : Fit P) (start : Q (initial fit).toPrefix)
    (safe : P.Safe) :
    ∃ p : Prefix P, Q p ∧ Realizable.Answers p.full ∧ ∀ t, Exited (P.env t) (p.s t) := by
  let a := initial fit
  obtain ⟨s,hq,last⟩ := keep.maximal (.whole a.toPrefix ⟨a.ok,fun _ => ⟨a,rfl⟩⟩)
    start safe.1 (stopCut_bound safe)
  exact ⟨s.prefix,hq,(StopCut.outcome last (protection_of_safe safe s.prefix)).resolve_right safe.2.2⟩

private theorem unrestricted : Invariant (P := P) (fun _ => True) where
  single a _ _ _ _ line off _ _ hv := by
    obtain ⟨w,ne,whole⟩ := ordinary a.fit a line off hv
    exact ⟨w,ne,whole,trivial⟩
  group _ _ _ _ := trivial

/-- A nonfinal cut of a fit program can include at least one more
record, unless an admitted prefix witnesses undefined behavior. -/
theorem stopCut_grow (s : StopCut P) (live : ¬s.Final) :
    (∃ s' : StopCut P, s.weight < s'.weight) ∨ P.Undefined :=
  (unrestricted.grow s trivial live).imp_left fun ⟨u,lt,_⟩ => ⟨u,lt⟩

/-- A largest cut of a defined program is final. -/
theorem stopCut_final (fit : Fit P) (hu : ¬P.Undefined)
    (bound : ∃ n, ∀ s : StopCut P, s.weight ≤ n) : ∃ s : StopCut P, s.Final := by
  obtain ⟨s₀,_⟩ := stopCut_nil fit
  obtain ⟨s,_,last⟩ := unrestricted.maximal s₀ trivial hu bound
  exact ⟨s,last⟩

/-- With protected counters and allocators, only three parts of safety
are needed. There is no undefined prefix, no hang, and the lengths
on admitted prefixes are bounded. -/
theorem serial (fit : Fit P) (guarded : Protection P) (hu : ¬P.Undefined)
    (bound : ∃ n, ∀ s : StopCut P, s.weight ≤ n) (hh : ¬P.Hangs) : SerialRealizable P := by
  obtain ⟨s,h⟩ := stopCut_final fit hu bound
  exact (stopCut_end h (guarded s.prefix)).resolve_right hh

/-- Complete runs with an execution in rank order. -/
theorem serial_of_safe (fit : Fit P) (safe : P.Safe) : SerialRealizable P :=
  serial fit (protection_of_safe safe) safe.1 (stopCut_bound safe) safe.2.2

omit [Fintype Th] in
theorem SerialRealizable.admitted (run : SerialRealizable P) : Realizable P := by
  obtain ⟨runs,hc,hr,E,G,rk,hx,hs⟩ := run
  exact ⟨runs,hc,hr,E,G,hx,Gen.admitted hx hs⟩

/-- Every fit, safe program has complete runs with an admitted execution. -/
theorem realizable_of_safe (fit : Fit P) (safe : P.Safe) : Realizable P :=
  (serial_of_safe fit safe).admitted

#print axioms protection_of_safe
#print axioms stopCut_grow
#print axioms stopCut_final
#print axioms serial
#print axioms serial_of_safe
#print axioms SerialRealizable.admitted
#print axioms realizable_of_safe

end Lachesis.Exist
