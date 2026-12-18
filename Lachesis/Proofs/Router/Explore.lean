import Proofs.Router.Audit
import Proofs.Router.Classify

/-!
# Admitted runs of the router

The audit gives site agreement for every operand actually present, even
before an instance fills. A dispute over the last state can therefore be
pursued through every record of the run. At that state the path proof
yields progress, the length bound and a trace of the memory effects.
Records issued past a failure (`Prog.Undefined`) leave this intact for
the stuck lane with the fewest meetings, whose meetings meet only runs.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded}
  {pre runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i m x : Nat} {s : State} {ins : Offers}

private theorem live : Live G (fun _ => True) t i := fun _ _ _ _ _ _ _ => trivial

private theorem agree (a : Audit ℓ d pre runs G (fun _ => True))
    (path : ∀ y : Challenge ℓ d, y.t.1.val = t.1.val → y.active y.rs.length (y.tape.st y.rs.length).meets)
    (hin : ∀ n ≤ m, ∀ u i k j o ins, ownAt runs u i k j = some (.meet (.meet t.1 (t.2.val/32) n) o ins) →
      i < (pre u).length)
    (ho : ownAt runs t i 0 0 = some (.meet (.meet t.1 (t.2.val/32) m) ⟨s.pc,x⟩ ins))
    (hs : Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) m
      ((ℓ.prog d).env t).lane ⟨s.pc,x⟩) :
    MeetOk s ins ∧ (m = 6 → ArgOk 0 ins) := by
  have h := suppliers (P := Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) m)
    a.met ho (fun u i k j o ins => a.sent path m hin u i k j o ins live)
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

/-- Follow a lane's run whose last state has no valid continuation meeting
the trace obligations. This includes every run ending at an exit, and the
run of a lane stopped at a failure whose meetings' instances hold only runs'
records (`hclosed`). -/
theorem Audit.follow (a : Audit ℓ d pre runs G (fun _ => True))
    (path : ∀ y : Challenge ℓ d, y.t.1.val = t.1.val → y.active y.rs.length (y.tape.st y.rs.length).meets)
    (hs : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (pre t) s)
    (hclosed : ∀ i k j l x ins, ownAt pre t i k j = some (.meet l x ins) →
      ∀ u i' k' j' y ins', ownAt runs u i' k' j' = some (.meet l y ins') → i' < (pre u).length)
    (hstop : ∀ k, (pre t).length ≤ 800 →
      Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (pre t) (pre t).length k →
      ¬∃ r z, Valid ((ℓ.prog d).env t) s r z) :
    ∃ y : Challenge ℓ d, y.t = t ∧ y.rs = pre t ∧
      y.u = wire (ℓ := ℓ) runs t.1 (t.2.val/32) ∧ y.tape.st y.rs.length = s := by
  obtain ⟨z,hz⟩ := of_run hs
  -- the lane visits the word of each earlier count too (`Warp.earlier`)
  have hin {i k j m o ins} (hi : i < (pre t).length)
      (ho : ownAt runs t i k j = some (.meet (.meet t.1 (t.2.val/32) m) o ins)) :
      ∀ n ≤ m, ∀ u i' k' j' o' ins', ownAt runs u i' k' j' = some (.meet (.meet t.1 (t.2.val/32) n) o' ins') →
        i' < (pre u).length := by
    intro n hn u i' k' j' o' ins' h'
    obtain ⟨q,hq⟩ : ∃ q, Warp.Visit (pre t) q (.meet t.1 (t.2.val/32) n) := by
      rcases hn.eq_or_lt with rfl | hn
      · exact ⟨i,a.visit hi ho⟩
      obtain ⟨q,-,hq⟩ := (Warp.earlier (env := (ℓ.prog d).env t)
        (fun a b h => by simpa [Warp.env_meet] using h) hs (a.visit hi ho)).2 n (Nat.zero_le _) hn
      exact ⟨q,hq⟩
    obtain ⟨k,j,x,y,hx⟩ := hq.at_event
    exact hclosed q k j _ x y hx u i' k' j' o' ins' h'
  refine ⟨{
    hc := a.hc
    hd := a.hd
    t := t
    rs := pre t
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
    have ho : ownAt runs t i 0 0 = some (.meet (.meet t.1 (t.2.val/32) m) ⟨(z.st i).pc,x⟩ ins) := by
      simp [ownAt,a.get hi,hv,meetEv,Warp.env_meet,hcnt]
    exact agree a path (hin (List.getElem?_eq_some_iff.1 hi).1 ho) ho hs
  · intro i m r x mt _ hi hcnt _ hv _
    obtain ⟨ho,hw⟩ := a.sync hi hcnt hv
    exact ⟨a.gathered live ho hw (a.sent path m (hin (List.getElem?_eq_some_iff.1 hi).1 ho)),trivial⟩

/-- Every meeting of runs lies in its lane's run. -/
private theorem closed {l : Loc} :
    ∀ u i' k' j' y ins', ownAt runs u i' k' j' = some (.meet l y ins') → i' < (runs u).length :=
  fun _ _ _ _ _ _ h => (Warp.visit h).length

/-- The definition of completeness also allows cancellation.
The router has no instruction that can issue it. -/
theorem Audit.follow_complete (a : Audit ℓ d runs runs G (fun _ => True))
    (h : (ℓ.prog d).Complete runs) (t : Fin ℓ.nctas × Fin ℓ.nthreads)
    (path : ∀ y : Challenge ℓ d, y.t.1.val = t.1.val → y.active y.rs.length (y.tape.st y.rs.length).meets) :
    ∃ y : Challenge ℓ d, y.t = t ∧ y.rs = runs y.t ∧
      y.u = wire (ℓ := ℓ) runs t.1 (t.2.val/32) ∧ Exited y.env (y.tape.st y.rs.length) := by
  obtain ⟨s,hs,hx⟩ := h t
  have done : Exited ((ℓ.prog d).env t) s := by
    apply hang_exit (D := fun _ => True) (checked_barrier a.hd) a.he a.run (fun _ _ => trivial)
    intro _
    rcases hx with h|⟨u,i,r,j,h,hr⟩
    · exact .inl h
    obtain ⟨e,he⟩ := a.he.own_event h
    exact .inr ⟨e,u,(u,i),r,trivial,he,hr⟩
  obtain ⟨y,ht,hr,hu,hz⟩ := a.follow path hs (fun _ _ _ _ _ _ _ => closed) (by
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
  have a : Audit ℓ d runs runs G (fun _ => True) :=
    ⟨hd,hc,hr.1,fun _ => List.prefix_refl _,hr.later,hr.2.1,he,.inl ⟨ha,fun _ => trivial⟩⟩
  obtain ⟨y,rfl,hy,hu,rfl⟩ := a.follow (fun y _ => (path y).1) hs (fun _ _ _ _ _ _ _ => closed)
    fun k hb ht hv => bad ⟨.inl hv,hb,k,ht⟩
  obtain ⟨_,hb,ht,hx,hm⟩ := path y
  rw [← hy,← hu] at bad
  exact bad ⟨.inr ⟨hx,hm⟩,hb,ht⟩

/-- **No admitted execution reaches a lane with no valid step**, past
failures included (`Prog.Undefined`). Take the stuck lane with the fewest
meetings: its meetings' instances hold only runs' records
(`Prog.Stuck.prefix_meetings`), so its path proof applies as to any run, and
it reaches an exit. -/
theorem defined (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (path : ∀ y : Challenge ℓ d, y.Finished) : ¬(ℓ.prog d).Undefined := by
  rintro ⟨pre,hst,runs,hb,hm,-,E,G,he,ha⟩
  obtain ⟨t,s,hs,⟨hx,hv⟩,hclosed⟩ := hst.prefix_meetings hb fun _ _ _ _ h => by
    simp only [Warp.env_meet,Loc.meet.injEq] at h
    exact h.2.2
  have a : Audit ℓ d pre runs G (fun _ => True) :=
    ⟨hd,hc,fun t => let ⟨s,_,h,_⟩ := hb t; ⟨s,h⟩,fun t => let ⟨_,tl,_,h,_⟩ := hb t; ⟨tl,h.symm⟩,
      fun t => let ⟨_,_,h,he,ht⟩ := hb t; Prog.issued_later h he ht,hm,he,.inl ⟨ha,fun _ => trivial⟩⟩
  obtain ⟨y,rfl,-,-,hz⟩ := a.follow (fun y _ => (path y).1) hs hclosed fun _ _ _ h =>
    let ⟨r,z,h⟩ := h; hv r z h
  have hE := (path y).2.2.2.1
  rw [hz] at hE
  exact hx hE

#print axioms explored
#print axioms defined

end Lachesis.Router
