import Proofs.Router.Challenge
import Proofs.Router.Suppliers
import Proofs.Router.LocalTrace
import Proofs.Kit.Warp.Visits

/-!
# Checking offers in every live prefix

Audit an admitted execution with all events done, or the done part of a
proposed stall. The path proof only needs reads at live records. A
returned warp wait is backed by live suppliers in every lane, so proving
that a single offer was sent correctly needs the offers of strictly
earlier meetings only.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m c w p : Nat}
  {r : StepOut Loc} {o : Offer} {ins : Offers} {s : State} {mt : Meet} {x : Nat}

/-- The same induction on meeting number works with either notion of
completion. A stall admits only a restriction of the execution. -/
structure Audit (ℓ : KLaunch) (d : KDecoded)
    (runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (D : E → Prop) : Prop where
  hd : decodeKernelText text = .ok d
  hc : Launch ℓ d
  hr : (ℓ.prog d).Runs runs
  he : (ℓ.prog d).Executes runs G
  done : (G.Admitted ∧ ∀ e, D e) ∨ G.HangAt D

namespace Audit

variable (a : Audit ℓ d runs G D)
include a

/-- Read events in stage zero and earlier stores belong to the admitted part. -/
private theorem visible (hl : Live G D t i) :
    ∃ (F : Type) (H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) F),
      (ℓ.prog d).ExecutesUpTo runs H ∧ H.Admitted ∧
      ∀ j k x, ownAt runs t j 0 k = some x →
        (j < i ∨ j = i ∧ ∃ fp sem v, x = .acc ⟨fp,.read sem .ret v⟩) →
        ∃ e, H.ev e = .own t (t,j) 0 x := by
  classical
  rcases a.done with ⟨ha,_⟩ | hh
  · exact ⟨_,G,a.he.upTo,ha,fun _ _ _ h _ => a.he.own_event h⟩
  obtain ⟨H,hp,ha,_⟩ := hh.2.2.2.2.2.2
  refine ⟨_,H,a.he.performs hh.2.1 hp,ha,?_⟩
  intro j k x h hj
  obtain ⟨e,he⟩ := a.he.own_event h
  refine ⟨⟨e,Live.done a.he hh hl he ?_⟩,hp.own he⟩
  rcases hj with h | ⟨rfl,_,_,_,rfl⟩
  · exact .inl h
  exact .inr ⟨rfl,rfl,by simp [Exec.blocks,Exec.acc?,he,Op.blocks]⟩

theorem param (z : Tape ((ℓ.prog d).env t) (runs t)) (hl : Live G D t i)
    (hi : (runs t)[i]? = some r) :
    Warp.ParamOk (Warp.paramVal d ℓ) ((ℓ.prog d).env t) (z.st i) r := by
  obtain ⟨_,_,he,ha,cover⟩ := a.visible hl
  obtain ⟨_,hpd,_,_,⟨_,_,_,_,hn,_⟩,_,_,_,hpw,_⟩ := Decoded.of a.hd
  refine Warp.param_step hpd a.hc.admits hn hpw a.hr he ha hi (z.step hi) ?_
  exact fun _ _ _ _ _ _ _ _ _ _ h => cover _ _ _ h (.inr ⟨rfl,_,_,_,rfl⟩)

theorem privateRead (hl : Live G D t i) {v : Val}
    (ht : Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) i 14) (hp : p < 8)
    (hi : (runs t)[i]? = some ⟨[[.acc ⟨localWord t p,.read .weak .ret v⟩]],[]⟩) :
    ∃ n ≤ 287, v = .num n ∧ Stored (runs t) i (localWord t p) n := by
  obtain ⟨_,_,he,ha,cover⟩ := a.visible hl
  obtain ⟨e,h⟩ := cover i 0 (.acc ⟨localWord t p,.read .weak .ret v⟩)
    (by simp [ownAt,hi]) (.inr ⟨rfl,_,_,_,rfl⟩)
  exact ht.local_value a.hd a.hr he ha hp hi h (fun _ hj _ ho => cover _ _ _ ho (.inl hj))

theorem instanceAt (hi : (runs t)[i]? = some r)
    (hm : Warp.MeetR r (.meet t.1 (t.2.val/32) m) o ins) :
    ins = wire (ℓ := ℓ) runs t.1 (t.2.val/32) m ∧
      wire (ℓ := ℓ) runs t.1 (t.2.val/32) m (((ℓ.prog d).env t).lane) = some o := by
  obtain ⟨k,j,h⟩ := hm
  have ho : ownAt runs t i k j = some (.meet (.meet t.1 (t.2.val/32) m) o ins) := by
    simpa only [ownAt,hi,Option.bind_some] using h
  exact ⟨wire_eq a.hr ho,wire_own a.hr ho⟩

/-- Both the simple warp operations and the barrier begin with the same
meeting and the same warp wait. -/
theorem sync (hi : (runs t)[i]? = some r) (hcount : s.meets = m)
    (ho : (m ≠ 6 ∧ r.own = syncEvs ((ℓ.prog d).env t) s x false mt) ∨
      (m = 6 ∧ ∃ v w, r.own = syncEvs ((ℓ.prog d).env t) s x false mt ++
        barEvs (Loc.bar t.1 0) 0 256 1 true v w)) :
    ownAt runs t i 0 0 = some (.meet (.meet t.1 (t.2.val/32) m) ⟨s.pc,x⟩ mt.1) ∧
    ownAt runs t i 1 0 = some (.acc ⟨[.meet t.1 (t.2.val/32) m],
      .read .weak (.wait (.reached 32)) mt.2.2⟩) := by
  have hw : ℓ.nthreads % 32 = 0 := by rw [a.hc.nthreads]
  rcases ho with ⟨_,h⟩ | ⟨_,_,_,h⟩ <;>
    simp [ownAt,hi,h,syncEvs,meetEv,Warp.env_meet,hcount,Warp.peers (d := d) hw t]

/-- Every offered operand at a returned warp wait has a live supplier. -/
theorem gathered (hl : Live G D t (i+1))
    (ho : ownAt runs t i 0 0 = some (.meet (.meet c w m) o ins)) {v : Val}
    (hw : ownAt runs t i 1 0 = some (.acc ⟨[.meet c w m],.read .weak (.wait (.reached 32)) v⟩))
    (hs : ∀ u i k j o ins, Live G D u i →
      ownAt runs u i k j = some (.meet (.meet c w m) o ins) →
      Sent (wire (ℓ := ℓ) runs c w) w m ((ℓ.prog d).env u).lane o) :
    Gathered (wire (ℓ := ℓ) runs c w) w m := by
  obtain ⟨b,hb⟩ := a.he.own_event hw
  have hm : ℓ.nthreads % 32 = 0 := by rw [a.hc.nthreads]
  have hpd := (Decoded.of a.hd).2.1
  unfold Gathered
  rcases a.done with ⟨ha,hD⟩ | hh
  · simpa only [wire_eq a.hr ho] using
      suppliers_full (P := Sent (wire (ℓ := ℓ) runs c w) w m) hpd hm a.hr a.he ha ho hb
        (fun u i k j o ins => hs u i k j o ins (fun e _ _ _ _ _ _ => hD e))
  simpa only [wire_eq a.hr ho] using suppliers_live hpd hm a.hr a.he hh ho hb
    (Live.done a.he hh hl hb (.inl (Nat.lt_succ_self _))) hs

/-- If a record already sent a valid operand, a disputed event at or after
it must be strictly later. Within a record the state fixes the meeting
number, and the warp instance fixes that lane's operand. -/
private theorem before {n : Nat} {o' : Offer} {ins' : Offers}
    (ho : ownAt runs t i k j = some (.meet (.meet t.1 (t.2.val/32) m) o ins))
    (bad : ¬ Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) m ((ℓ.prog d).env t).lane o)
    (hp : p ≤ i)
    (ho' : ownAt runs t p 0 0 = some (.meet (.meet t.1 (t.2.val/32) n) o' ins'))
    (good : Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) n ((ℓ.prog d).env t).lane o') :
    p < i ∧ n < m := by
  rcases hp.eq_or_lt with rfl | hp
  · obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨s,z,hv⟩ := Warp.valid_at (a.hr.1 t).choose_spec hr
    obtain ⟨_,_,_,_,hs⟩ := Warp.stepFacts hv
    have h' : (r.own[0]?).bind (·[0]?) =
        some (.meet (.meet t.1 (t.2.val/32) n) o' ins') := by
      simpa only [ownAt,hr,Option.bind_some] using ho'
    have hm := (hs.meet _ _ _ ⟨k,j,h⟩).2.2.1
    have hn := (hs.meet _ _ _ ⟨0,0,h'⟩).2.2.1
    obtain rfl : m = n := (Loc.meet.inj (hm.trans hn.symm)).2.2
    obtain rfl : o = o' := Option.some.inj ((wire_own a.hr ho).symm.trans (wire_own a.hr ho'))
    exact (bad good).elim
  obtain ⟨n',hn,he⟩ := (Warp.visit ho).before a.hr hp (Warp.visit ho')
  obtain rfl : n = n' := (Loc.meet.inj he).2.2
  exact ⟨hp,hn⟩

/-- Every live meeting sent a permitted operand, including a meeting that
has neither returned nor seen a complete set of other lanes. -/
theorem sent (path : ∀ y : Challenge ℓ d, y.t.1.val = c →
    y.active y.rs.length (y.tape.st y.rs.length).meets) (m : Nat) :
    ∀ t i k j o ins, Live G D t i →
      ownAt runs t i k j = some (.meet (.meet c w m) o ins) →
      Sent (wire (ℓ := ℓ) runs c w) w m ((ℓ.prog d).env t).lane o := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro t i k j o ins hl ho
  obtain ⟨rfl,rfl⟩ := (Warp.visit ho).location a.hr
  by_contra bad
  obtain ⟨z,_⟩ := of_run (a.hr.1 t).choose_spec
  have hlen := (Warp.visit ho).length
  have live {p} (hp : p ≤ i) : Live G D t p :=
    fun e q l x he hq => hl e q l x he (hq.trans_le hp)
  suffices ∃ y : Challenge ℓ d, y.t.1.val = t.1.val ∧ ¬ y.active y.rs.length
      (y.tape.st y.rs.length).meets by
    obtain ⟨y,hc,hy⟩ := this
    exact hy (path y hc)
  refine ⟨{
    hc := a.hc
    hd := a.hd
    t := t
    rs := runs t
    u := wire (ℓ := ℓ) runs t.1 (t.2.val/32)
    tape := z
    active := fun p _ => p ≤ i
    initial := Nat.zero_le _
    more := fun hp _ _ _ _ => hp.trans_lt hlen
    next := ?_
    param := fun hp => a.param z (live hp)
    privateRead := fun hp => a.privateRead (live hp)
    instanceAt := a.instanceAt
    failed := ?_
    returned := ?_ },rfl,?_⟩
  · intro p n r hp hr hn
    rcases hp.eq_or_lt with rfl | hp
    · have he : (r.own[k]?).bind (·[j]?) =
          some (.meet (.meet t.1 (t.2.val/32) m) o ins) := by
        simpa only [ownAt,hr,Option.bind_some] using ho
      obtain ⟨st,hs,hm⟩ := Warp.MeetR.mem ⟨k,j,he⟩
      exact (hn.2 st hs _ _ _ hm).elim
    exact hp
  · intro p n r x ins hp hr hmeet hcount hf _ hs
    have h : ownAt runs t p 0 0 =
        some (.meet (.meet t.1 (t.2.val/32) n) ⟨(z.st p).pc,x⟩ ins) := by
      simp [ownAt,hr,hmeet,meetEv,Warp.env_meet,hcount]
    have hp' := (a.before ho bad hp h hs).1
    exact (Bool.false_ne_true ((z.fault_free (by omega)).symm.trans hf)).elim
  · intro p n r x mt hp hr hcount _ hsync hs
    obtain ⟨h,hw⟩ := a.sync hr hcount hsync
    obtain ⟨hp',hn⟩ := a.before ho bad hp h hs
    exact ⟨a.gathered (live hp') h hw (ih n hn),hp'⟩
  · exact fun hp => Nat.not_lt_of_ge hp hlen

#print axioms sent

end Audit

end Lachesis.Router
