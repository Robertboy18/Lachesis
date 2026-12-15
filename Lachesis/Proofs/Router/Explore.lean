import Proofs.Router.Audit
import Proofs.Router.Classify

/-!
# Admitted runs of the router

The audit gives site agreement for every operand actually present, even
before an instance fills. A dispute over the last state can therefore be
pursued through every record of the run. At that state the path proof
yields progress, the length bound and a trace of the memory effects.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i m x : Nat} {s : State} {ins : Offers}

private theorem live : Live G (fun _ => True) t i := fun _ _ _ _ _ _ _ => trivial

private theorem agree (a : Audit ℓ d runs G (fun _ => True))
    (path : ∀ y : Challenge ℓ d, y.t.1.val = t.1.val → y.active y.rs.length (y.tape.st y.rs.length).meets)
    (ho : ownAt runs t i 0 0 = some (.meet (.meet t.1 (t.2.val/32) m) ⟨s.pc,x⟩ ins))
    (hs : Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) m
      ((ℓ.prog d).env t).lane ⟨s.pc,x⟩) :
    MeetOk s ins ∧ (m = 6 → ArgOk 0 ins) := by
  have h := suppliers (P := Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) m)
    a.hr ho (fun u i k j o ins => a.sent path m u i k j o ins live)
  simp only [MeetOk,ArgOk,Offers.all,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro q
    cases he : ins q with
    | none => rfl
    | some o =>
      have hsite : o.site = s.pc := (h q o he).site.trans hs.site.symm
      simp [hsite]
  · intro hm q
    cases he : ins q with
    | none => rfl
    | some o => simp [(h q o he).bar hm]

/-- Follow a run whose last state has no valid continuation meeting
the trace obligations. This includes every run ending at an exit. -/
theorem Audit.follow (a : Audit ℓ d runs G (fun _ => True))
    (path : ∀ y : Challenge ℓ d, y.t.1.val = t.1.val → y.active y.rs.length (y.tape.st y.rs.length).meets)
    (hs : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s)
    (hstop : ∀ k, (runs t).length ≤ 800 →
      Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k →
      ¬∃ r z, Valid ((ℓ.prog d).env t) s r z) :
    ∃ y : Challenge ℓ d, y.t = t ∧ y.rs = runs t ∧
      y.u = wire (ℓ := ℓ) runs t.1 (t.2.val/32) ∧ y.tape.st y.rs.length = s := by
  obtain ⟨z,hz⟩ := of_run hs
  refine ⟨{
    hc := a.hc
    hd := a.hd
    t := t
    rs := runs t
    u := wire (ℓ := ℓ) runs t.1 (t.2.val/32)
    tape := z
    active := fun _ _ => True
    initial := trivial
    more := ?_
    next := fun _ _ _ => trivial
    param := fun _ => a.param z live
    privateRead := fun _ => a.privateRead live
    instanceAt := a.instanceAt
    failed := ?_
    returned := ?_ },rfl,rfl,rfl,hz⟩
  · intro i k _ hi hb ht hp
    rcases hi.eq_or_lt with rfl | hi
    · exact (hstop k hb ht (hz ▸ hp)).elim
    exact hi
  · intro i m r x ins _ hi hv hcnt _ _ hs
    refine agree (i := i) a path ?_ hs
    simp [ownAt,hi,hv,meetEv,Warp.env_meet,hcnt]
  · intro i m r x mt _ hi hcnt _ hv _
    obtain ⟨ho,hw⟩ := a.sync hi hcnt hv
    exact ⟨a.gathered live ho hw (a.sent path m),trivial⟩

/-- The definition of completeness also allows cancellation.
The router has no instruction that can issue it. -/
theorem Audit.follow_complete (a : Audit ℓ d runs G (fun _ => True))
    (h : (ℓ.prog d).Complete runs) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    (path : ∀ y : Challenge ℓ d, y.t.1.val = t.1.val → y.active y.rs.length (y.tape.st y.rs.length).meets) :
    ∃ y : Challenge ℓ d, y.t = t ∧ y.rs = runs y.t ∧
      y.u = wire (ℓ := ℓ) runs t.1 (t.2.val/32) ∧ Exited y.env (y.tape.st y.rs.length) := by
  obtain ⟨s,hs,hx⟩ := h t
  have done : Exited ((ℓ.prog d).env t) s := by
    apply hang_exit (D := fun _ => True) (checked_barrier a.hd) a.he a.hr (fun _ _ => trivial)
    intro _
    rcases hx with h|⟨u,i,r,j,h,hr⟩
    · exact .inl h
    obtain ⟨e,he⟩ := a.he.own_event h
    exact .inr ⟨e,u,(u,i),r,trivial,he,hr⟩
  obtain ⟨y,ht,hr,hu,hz⟩ := a.follow path hs (by
    rintro k _ _ ⟨r,z,hv⟩
    unfold Valid at hv
    rw [done] at hv
    exact hv)
  exact ⟨y,ht,by rw [ht,hr],hu,by rw [hz,Challenge.env,ht]; exact done⟩

/-- Every admitted run, whether complete or stopped at an arbitrary
prefix, has a legal continuation or has exited after its last meeting.
Its events are classified by the same trace that bounds the writes. -/
theorem explored (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (path : ∀ y : Challenge ℓ d, y.Finished) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) (s : State)
    (hs : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) :
    Progress ((ℓ.prog d).env t) s ∧ (runs t).length ≤ 800 ∧
    ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k := by
  by_contra bad
  have a : Audit ℓ d runs G (fun _ => True) := ⟨hd,hc,hr,he,.inl ⟨ha,fun _ => trivial⟩⟩
  obtain ⟨y,rfl,hy,hu,rfl⟩ := a.follow (fun y _ => (path y).1) hs fun k hb ht hv => bad ⟨.inl hv,hb,k,ht⟩
  obtain ⟨_,hb,ht,hx,hm⟩ := path y
  rw [← hy,← hu] at bad
  exact bad ⟨.inr ⟨hx,hm⟩,hb,ht⟩

#print axioms explored

end Lachesis.Router
