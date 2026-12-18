import Proofs.Kit.Round
import Tools.ExtendRel

/-!
# Restricting an admitted execution

Keep events with their issuers and copy sources (`RestrictsTo`), their earlier program
order events and the source of every byte they read. Restrict reads-from, coherence and
the Fence-SC order. This suffices for admission of the smaller execution. In particular
removing an intervening group commit could change which group an operation belongs to,
so the program-order premise matters in the proof of `GroupComplete`.

None of the fault, race, stall or completion judgments is assumed hereditary.
-/

namespace Lachesis.Exec

set_option linter.unusedSectionVars false

variable {I : Ids} {E : Type}

/-- A restriction closed under program order and reads-from, retaining the observed relations. -/
structure Closed (G : Exec I E) (D : E → Prop) (H : Exec I {e // D e}) : Prop where
  res : G.RestrictsTo D H
  po_before : ∀ a b, D b → G.po a b → D a
  source : ∀ a l b, D b → G.rf a l b → D a
  rf : ∀ a l b, H.rf a l b ↔ G.rf a.val l b.val
  co : ∀ a b, H.co a b ↔ G.co a.val b.val
  sc : ∀ a b, H.sc a b ↔ G.sc a.val b.val

namespace Closed

variable {G : Exec I E} {D : E → Prop} {H : Exec I {e // D e}} (h : G.Closed D H)

include h

private theorem reads (x : {e // D e}) : H.Reads x ↔ G.Reads x.val := (h.res.agree x).2.1
private theorem fp (x : {e // D e}) : H.fp x = G.fp x.val := (h.res.agree x).1
private theorem mem (x : {e // D e}) : H.IsMemOp x ↔ G.IsMemOp x.val :=
  or_congr (h.reads x) (h.res.Writes x)
private theorem overlap (x y : {e // D e}) : H.Overlap x y ↔ G.Overlap x.val y.val := by
  simp only [Overlap, h.res.In]
private theorem same (x y : {e // D e}) : H.SameFp x y ↔ G.SameFp x.val y.val := by
  simp only [SameFp, h.res.In]

private theorem acc (x : {e // D e}) :
    G.acc? x.val = (H.acc? x).map fun a => ⟨a.1, a.2.mapR Subtype.val⟩ := by
  unfold Exec.acc?
  rw [← h.res.1]
  cases H.ev x with
  | init | unit => rfl
  | own t r k y =>
    cases y with
    | acc a =>
      simp only [Event.mapE,Option.map_some,Op.mapR_mapR]
      congr; funext u; exact u.elim
    | _ => rfl

private theorem issue (x : {e // D e}) : G.issueOf x.val = (H.issueOf x).map Subtype.val := by
  unfold Exec.issueOf
  rw [← h.res.1]
  cases H.ev x <;> rfl

private theorem async (x : {e // D e}) : G.asyncOp x.val = H.asyncOp x := by
  unfold Exec.asyncOp
  rw [← h.res.1]
  cases H.ev x <;> first | rfl | (cases ‹Ev I.Loc› <;> rfl)

private theorem thread (x : {e // D e}) : H.thOf x = G.thOf x.val := by
  unfold Exec.thOf
  rw [← h.res.1]
  cases H.ev x with
  | init | own => rfl
  | unit i a => simp only [Event.mapE,← h.res.1]; cases H.ev i <;> rfl

private theorem cta (x : {e // D e}) : H.ctaOf x = G.ctaOf x.val := by
  unfold Exec.ctaOf
  rw [← h.res.1,h.thread,h.res.2.2.1,h.res.2.2.2.2.1,h.res.2.2.2.2.2.1]
  cases H.ev x <;> cases G.thOf x.val <;> rfl

private theorem clu (x : {e // D e}) : H.cluOf x = G.cluOf x.val := by
  simp only [cluOf,h.cta,h.res.2.2.2.1]

private theorem proxy (x : {e // D e}) : H.proxy x = G.proxy x.val := by
  unfold Exec.proxy
  rw [← h.res.1]
  cases H.ev x <;> simp [Event.mapE,h.async,h.res.2.2.2.2.1]

private theorem body (x : {e // D e}) : H.IsBodyAccess x ↔ G.IsBodyAccess x.val := by
  unfold Exec.IsBodyAccess
  rw [← h.res.1]
  cases H.ev x <;> simp [Event.mapE]

private theorem signal (x : {e // D e}) : H.IsSignal x ↔ G.IsSignal x.val := by
  unfold Exec.IsSignal
  rw [← h.res.1]
  cases H.ev x <;> simp [Event.mapE]

private theorem obj (x : {e // D e}) : H.obj x = G.obj x.val := by
  simp only [Exec.obj,h.acc]
  cases H.acc? x <;> simp

private theorem blocks (x : {e // D e}) : H.blocks x = G.blocks x.val := by
  simp only [Exec.blocks,h.acc]
  cases H.acc? x <;> simp

private theorem operand (x : {e // D e}) : H.operand? x = G.operand? x.val := by
  simp only [Exec.operand?,h.acc]
  cases H.acc? x <;> simp

private theorem scope? (x : {e // D e}) : H.scope? x = G.scope? x.val := by
  unfold Exec.scope?
  rw [← h.res.1,h.acc]
  cases H.ev x <;> cases H.acc? x <;> simp [Event.mapE]
  all_goals cases ‹Ev I.Loc› <;> first | rfl | (cases ‹Fence› <;> rfl)

private theorem strong (x : {e // D e}) : H.strong x = G.strong x.val := by simp only [Exec.strong,h.scope?]

private theorem rel (x : {e // D e}) : H.rel x = G.rel x.val := by
  unfold Exec.rel
  rw [← h.res.1,h.acc]
  cases H.ev x <;> cases H.acc? x <;> simp [Event.mapE]
  all_goals cases ‹Ev I.Loc› <;> first | rfl | (cases ‹Fence› <;> rfl)

private theorem acq (x : {e // D e}) : H.acq x = G.acq x.val := by
  unfold Exec.acq
  rw [← h.res.1,h.acc]
  cases H.ev x <;> cases H.acc? x <;> simp [Event.mapE]
  all_goals cases ‹Ev I.Loc› <;> first | rfl | (cases ‹Fence› <;> rfl)

private theorem query (x : {e // D e}) : H.relaxedQuery x = G.relaxedQuery x.val := by
  simp only [Exec.relaxedQuery,h.acq,h.acc]
  cases H.acc? x <;> simp

private theorem scope (s : Scope) (x y : {e // D e}) :
    H.ScopeIncludes s x y ↔ G.ScopeIncludes s x.val y.val := by
  cases s <;> simp [ScopeIncludes,h.cta,h.clu]

private theorem ms (x y : {e // D e}) : H.MorallyStrong x y ↔ G.MorallyStrong x.val y.val := by
  simp only [MorallyStrong,SameThread,h.res.own_iff,h.strong,h.scope,Exec.scope,h.scope?,h.proxy,h.mem,h.same]

private theorem atomic (x y : {e // D e}) : H.AtomicWith x y ↔ G.AtomicWith x.val y.val := by
  simp only [AtomicWith,h.ms,h.obj,h.same]

private theorem waitSat (ha : G.WaitsSatisfied) : H.WaitsSatisfied := by
  intro r a he hb
  have hp : (⟨a.1,a.2.mapR Subtype.val⟩ : Σ p, Op E p) ∈ G.acc? r.val := by
    rw [h.acc,Option.mem_def.mp he]; rfl
  simpa using ha _ _ hp (by simpa using hb)

private theorem wf (ha : G.WF) : H.WF := by
  constructor
  · intro w l r hr
    simp only [h.res.Writes,h.reads,h.res.In]
    exact ha.rf_wf _ _ _ ((h.rf _ _ _).mp hr)
  · intro r l hd hi hm
    obtain ⟨w,hw⟩ := ha.rf_total _ _ ((h.reads _).mp hd) (mt (h.res.IsInit _).mpr hi) ((h.res.In _ _).mp hm)
    exact ⟨⟨w,h.source _ _ _ r.property hw⟩,(h.rf _ _ _).mpr hw⟩
  · intro w w' l r hr hr'
    exact Subtype.ext (ha.rf_unique _ _ _ _ ((h.rf _ _ _).mp hr) ((h.rf _ _ _).mp hr'))
  · intro r hd hi
    have hr := ha.rv_wf _ ((h.reads _).mp hd) (mt (h.res.IsInit _).mpr hi)
    rw [h.fp,h.res.rv]
    unfold Returns at hr ⊢
    rw [h.res.2.2.2.2.1]
    constructor
    · rintro ⟨w,l,hw,ho⟩
      obtain ⟨u,p,hf,hu,hv⟩ := hr.1 ⟨w.val,l,(h.rf _ _ _).mp hw,(h.res.wv w) ▸ ho⟩
      let x : {e // D e} := ⟨u,h.source _ _ _ r.property hf⟩
      exact ⟨x,p,(h.rf _ _ _).mpr hf,by rwa [h.res.wv],by rwa [h.res.wv]⟩
    · intro src
      obtain ⟨hk,hs⟩ := hr.2 (by
        intro w l hw
        let u : {e // D e} := ⟨w,h.source _ _ _ r.property hw⟩
        exact (h.res.wv u) ▸ src u l ((h.rf _ _ _).mpr hw))
      refine ⟨hk,fun w l i j x hw hl hf hx => ?_⟩
      rw [h.fp] at hf
      rw [h.res.wv] at hx
      exact hs w.val l i j x ((h.rf _ _ _).mp hw) hl hf hx
  · intro x y hc
    simp only [h.res.Writes,h.overlap]
    exact ha.co_wf _ _ ((h.co _ _).mp hc)
  · exact fun a => mt (h.co _ _).mp (ha.co_irrefl _)
  · exact fun a b c hab hbc ov => (h.co _ _).mpr
      (ha.co_trans _ _ _ ((h.co _ _).mp hab) ((h.co _ _).mp hbc) ((h.overlap _ _).mp ov))
  · intro a b hw hw' ho ne
    rw [h.co,h.co]
    exact ha.co_total _ _ ((h.res.Writes _).mp hw) ((h.res.Writes _).mp hw') ((h.overlap _ _).mp ho)
      (mt Subtype.ext ne)
  · intro a b hi hw hw' ho ne
    exact (h.co _ _).mpr (ha.co_init _ _ ((h.res.IsInit _).mp hi) ((h.res.Writes _).mp hw)
      ((h.res.Writes _).mp hw') ((h.overlap _ _).mp ho) (mt Subtype.ext ne))
  · intro a b hs
    simp only [ScFence,h.res.own_iff]
    exact ha.sc_wf _ _ ((h.sc _ _).mp hs)
  · intro a b ha' hb hm ne
    simp only [ScFence,h.res.own_iff] at ha' hb
    rw [h.sc,h.sc]
    exact ha.sc_total _ _ ha' hb ((h.ms _ _).mp hm) (mt Subtype.ext ne)

variable {x y : {e // D e}}

private theorem issued {c : AsyncOp} (hc : H.Issued x y c) : G.Issued x.val y.val c := by
  simp only [Issued,h.issue,h.async,hc.1,hc.2,Option.map_some,and_self]

private theorem group (bulk : Bool) (c : {e // D e}) :
    H.IsCommitGroup bulk c ↔ G.IsCommitGroup bulk c.val := by simp only [IsCommitGroup,h.res.own_iff]

private theorem newer {bulk k} (hc : H.NewerGroups bulk x y k) : G.NewerGroups bulk x.val y.val k := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih =>
    obtain ⟨a,h₁,h₂,hg,hn⟩ := hc
    exact ⟨a.val,h.res.po.mp h₁,h.res.po.mp h₂,(h.group ..).mp hg,ih hn⟩

private theorem complete {bulk k} (hc : H.GroupComplete bulk x y k) : G.GroupComplete bulk x.val y.val k := by
  obtain ⟨c,h₁,h₂,hg,hf,hn⟩ := hc
  refine ⟨c.val,h.res.po.mp h₁,h.res.po.mp h₂,(h.group ..).mp hg,?_,h.newer hn⟩
  intro a hxa hac ha
  let b : {e // D e} := ⟨a,h.po_before _ _ c.property hac⟩
  exact hf b (h.res.po.mpr hxa) (h.res.po.mpr hac) ((h.group ..).mpr ha)

private theorem tracked (ht : H.TrackedBy x y) : G.TrackedBy x.val y.val := by
  obtain ⟨hb,j,c,hi,ha⟩ := ht
  refine ⟨(h.body _).mp hb,j.val,c,h.issued hi,?_⟩
  unfold TrackedByArm at ha ⊢
  rw [← h.res.1]
  generalize H.ev y = ey at ha ⊢
  cases ey with
  | init => contradiction
  | unit i s =>
    simp only [Event.mapE,Op.obj_mapR,h.async]
    exact ⟨ha.1,h.res.po.mp ha.2.1,ha.2.2⟩
  | own t r k e =>
    cases e <;> try contradiction
    case asyncWait d =>
      cases d with
      | group _ _ => exact ⟨h.res.po.mp ha.1,ha.2.1,h.complete ha.2.2⟩
      | groupRead _ => exact ⟨h.res.po.mp ha.1,ha.2.1,h.complete ha.2.2.1,by rw [← h.operand]; exact ha.2.2.2⟩
      | tcLd | tcSt => exact ⟨h.res.po.mp ha.1,ha.2⟩

private theorem completed (hc : H.CompletedBy x y) : G.CompletedBy x.val y.val := by
  refine ⟨(h.body _).mp hc.1,?_⟩
  rcases hc.2 with ⟨⟨i,hx,hy⟩,hs⟩ | ht
  · exact .inl ⟨⟨i.val,by rw [h.issue,hx]; rfl,by rw [h.issue,hy]; rfl⟩,(h.signal _).mp hs⟩
  · exact .inr (h.tracked ht)

private theorem pipe (hp : H.Pipe x y) : G.Pipe x.val y.val := by
  obtain ⟨hx,hy,i,j,a,b,hi,hj,ho,hp⟩ := hp
  exact ⟨(h.body _).mp hx,(h.body _).mp hy,_,_,_,_,h.issued hi,h.issued hj,h.res.po.mp ho,
    by rw [← h.operand,← h.operand]; exact hp⟩

private theorem obs (ho : H.Obs x y) : G.Obs x.val y.val := by
  rcases ho with ho | ⟨ho,hm⟩
  · left
    exact Relation.TransGen.lift Subtype.val (fun a b ⟨⟨l,hf⟩,hs⟩ =>
      ⟨⟨l,(h.rf _ _ _).mp hf⟩,(h.ms a b).mp hs⟩) x y ho
  · right
    refine ⟨?_,(h.ms _ _).mp hm⟩
    exact Relation.TransGen.lift Subtype.val (fun a b ⟨⟨l,hf⟩,hs⟩ =>
      ⟨⟨l,(h.rf _ _ _).mp hf⟩,(h.atomic a b).mp hs⟩) x y ho

private theorem release (hr : H.RelPattern x y) : G.RelPattern x.val y.val := by
  refine ⟨(h.res.Writes _).mp hr.1,(h.rel _) ▸ hr.2.1,?_⟩
  rcases hr.2.2 with rfl | ⟨hs,⟨hp,hf⟩|⟨hm,i,hi,ha,hp⟩⟩
  · exact .inl rfl
  · simp only [IsMemFence,h.res.own_iff,h.res.Writes,h.same] at hf
    exact .inr ⟨(h.strong _) ▸ hs,.inl ⟨h.res.po.mp hp,hf⟩⟩
  · simp only [IsMemFence,h.res.own_iff] at hm
    exact .inr ⟨(h.strong _) ▸ hs,.inr ⟨hm,i.val,by rw [h.issue,hi]; rfl,by rwa [h.async],h.res.po.mp hp⟩⟩

private theorem heads (ha : H.HeadsAcquire x) : G.HeadsAcquire x.val := by
  obtain ⟨a,hm,hr,ha,hq⟩ := ha
  exact ⟨⟨a.1,a.2.mapR Subtype.val⟩,by rw [h.acc,Option.mem_def.mp hm]; rfl,
    by simpa using hr,by simpa using ha,by rwa [← h.query]⟩

private theorem acquire (ha : H.AcqPattern x y) : G.AcqPattern x.val y.val := by
  refine ⟨h.heads ha.1,(h.acq _) ▸ ha.2.1,?_⟩
  rcases ha.2.2 with rfl | ⟨hs,hp,hf|⟨hh,he⟩⟩
  · exact .inl rfl
  · simp only [IsMemFence,h.res.own_iff] at hf
    exact .inr ⟨(h.strong _) ▸ hs,h.res.po.mp hp,.inl hf⟩
  · exact .inr ⟨(h.strong _) ▸ hs,h.res.po.mp hp,.inr ⟨h.heads hh,(h.same _ _).mp he⟩⟩

private theorem sync (hs : H.Sync x y) : G.Sync x.val y.val := by
  refine ⟨?_,(h.ms ..).mp hs.2.1,mt Subtype.ext hs.2.2⟩
  rcases hs.1 with hsc|⟨w,r,hr,ho,ha⟩
  · exact .inl ((h.sc ..).mp hsc)
  · exact .inr ⟨_,_,h.release hr,h.obs ho,h.acquire ha⟩

private theorem wait (hw : H.IsWait x) : G.IsWait x.val := by
  rcases hw with hb|⟨ht,u,hu⟩
  · exact .inl (by rwa [← h.blocks])
  · simp only [IsThread,h.res.own_iff] at ht
    exact .inr ⟨ht,_,h.tracked hu⟩

private theorem effect (he : H.Effect x) : G.Effect x.val := by
  rcases he with hw|ho|⟨u,hu⟩|he
  · exact .inl ((h.res.Writes _).mp hw)
  · exact .inr (.inl (by rwa [← h.obj]))
  · exact .inr (.inr (.inl ⟨u.val,by rw [h.issue,hu]; rfl⟩))
  · simp only [IsExit,h.res.own_iff] at he
    exact .inr (.inr (.inr he))

private theorem enables (he : H.Enables x y) : G.Enables x.val y.val := by
  rcases he with ⟨hw,hp,ha|⟨he,hd⟩⟩|hi|⟨hc,hn⟩
  · exact .inl ⟨h.wait hw,h.res.po.mp hp,.inl (by rwa [← h.acq])⟩
  · simp only [WriteOnly,h.reads,h.res.Writes,h.strong] at hd
    exact .inl ⟨h.wait hw,h.res.po.mp hp,.inr ⟨h.effect he,hd⟩⟩
  · exact .inr (.inl (by rw [h.issue,hi]; rfl))
  · simp only [h.reads,h.res.Writes] at hn
    exact .inr (.inr ⟨h.completed hc,hn⟩)

private theorem before (hb : H.Before x y) : G.Before x.val y.val := by
  refine Relation.TransGen.lift Subtype.val ?_ x y hb
  intro a b he
  rcases he with he | hf
  · exact .inl (h.enables he)
  · simp only [WaitRf,h.obj,h.blocks,h.reads,h.rf,h.res.IsInit] at hf
    exact .inr hf

private theorem causalPo (hp : H.CausalPo x y) : G.CausalPo x.val y.val := by
  have kinds (z : {e // D e}) :
      H.startsTcgen05 z = G.startsTcgen05 z.val ∧ H.tcgen05 z = G.tcgen05 z.val ∧
      H.tcBeforeFence z = G.tcBeforeFence z.val ∧ H.tcAfterFence z = G.tcAfterFence z.val := by
    simp only [startsTcgen05,tcgen05,tcBeforeFence,tcAfterFence,← h.res.1]
    cases H.ev z with
    | own _ _ _ e =>
      cases e <;> try exact ⟨rfl,rfl,rfl,rfl⟩
      case fence f => cases f <;> exact ⟨rfl,rfl,rfl,rfl⟩
      case asyncWait d => cases d <;> exact ⟨rfl,rfl,rfl,rfl⟩
    | _ => exact ⟨rfl,rfl,rfl,rfl⟩
  simpa only [CausalPo,h.res.po,(kinds x).1,(kinds x).2.1,(kinds y).2.1,
    (kinds x).2.2.1,(kinds y).2.2.2] using hp

private theorem base (hb : H.BasePath x y) : G.BasePath x.val y.val := by
  refine Relation.TransGen.lift Subtype.val ?_ x y hb
  rintro a b (hp | ⟨hs,hn⟩ | hp | ⟨hi,hr⟩)
  · exact .inl (h.causalPo hp)
  · simp only [IsMbarInitFence,h.res.own_iff] at hn
    exact .inr (.inl ⟨h.sync hs,hn⟩)
  · exact .inr (.inr (.inl (h.pipe hp)))
  · exact .inr (.inr (.inr ⟨⟨(h.body _).mp hi.1,by rw [h.issue,hi.2]; rfl⟩,by rw [← h.rel]; exact hr⟩))

private theorem carried (hc : H.CarriedBy x y) : G.CarriedBy x.val y.val := by
  rcases hc with hc|⟨hi,f,hp,hf,hs⟩
  · exact .inl (h.completed hc)
  simp only [IsMbarInit,h.res.own_iff] at hi
  simp only [IsMbarInitFence,h.res.own_iff] at hf
  exact .inr ⟨hi,f.val,h.res.po.mp hp,hf,h.sync hs⟩

private theorem baseCause (hc : H.BaseCause x y) : G.BaseCause x.val y.val := by
  obtain ⟨s,i,hs,hi,hb⟩ := hc
  refine ⟨s.val,i.val,?_,?_,?_⟩
  · cases hs with
    | refl => exact .refl
    | single hs => exact .single (h.carried hs)
  · cases hi with
    | refl => exact .refl
    | single hi => exact .single ⟨(h.body _).mp hi.1,by rw [h.issue,hi.2]; rfl⟩
  · cases hb with
    | refl => exact .refl
    | single hb => exact .single (h.base hb)

private theorem proxyPreserved (hp : H.ProxyPreserved x y) : G.ProxyPreserved x.val y.val := by
  refine ⟨mt Subtype.ext hp.1,?_⟩
  rcases hp.2 with ⟨hb,he,hc⟩|⟨f,⟨hn,ha⟩,hx,hy⟩
  · simp only [h.cta,h.proxy] at he hc
    exact .inl ⟨h.baseCause hb,he,hc⟩
  · refine .inr ⟨f.val,⟨by rwa [← h.proxy,← h.proxy],?_⟩,h.baseCause hx,h.baseCause hy⟩
    rcases ha with ⟨t,r,k,sp,hf,hc⟩|⟨⟨i,hi,hb⟩,hc⟩
    · simp only [h.res.In,h.res.2.2.2.2.1,h.res.2.2.2.2.2.1,h.res.2.2.2.1,h.clu,h.cta] at hc
      exact .inl ⟨_,_,_,_,h.res.own_iff.mp hf,hc⟩
    · exact .inr ⟨⟨i.val,by rw [h.issue,hi]; rfl,by rwa [h.async]⟩,h.completed hc⟩

/-- A causal path inside the restriction is still a causal path in the original execution. -/
theorem cause (hc : H.Cause x y) : G.Cause x.val y.val := by
  rcases hc with hp|⟨z,ho,hq,hp⟩|⟨hi,hs,hf,⟨i,hi',hb⟩|⟨a,ha,hb⟩⟩
  · exact .inl (h.proxyPreserved hp)
  · exact .inr (.inl ⟨_,h.obs ho,by rwa [← h.query],h.proxyPreserved hp⟩)
  · simp only [IsMbarInit,h.res.own_iff] at hi
    exact .inr (.inr ⟨hi,(h.signal _).mp hs,(h.same ..).mp hf,
      .inl ⟨i.val,by rw [h.issue,hi']; rfl,h.baseCause hb⟩⟩)
  · simp only [IsMbarInit,h.res.own_iff] at hi
    exact .inr (.inr ⟨hi,(h.signal _).mp hs,(h.same ..).mp hf,
      .inr ⟨_,h.completed ha,h.baseCause hb⟩⟩)

private theorem dep (hd : H.Dep x y) : G.Dep x.val y.val := by
  rcases hd with ⟨i,fp,he⟩|⟨hr,i,d,s,t,fp,w,n,hi,he⟩|⟨l,hf⟩
  · exact .inl ⟨i.val,fp,by rw [← h.res.1,he]; rfl⟩
  · exact .inr (.inl ⟨(h.reads _).mp hr,i.val,d,s,t,fp,w,n,h.issued hi,by rw [← h.res.1,he]; rfl⟩)
  · exact .inr (.inr ⟨_,(h.rf ..).mp hf⟩)

private theorem com (hc : H.Com x y) : G.Com x.val y.val := by
  rcases hc with ⟨l,hf⟩|⟨hw,hw',hc⟩|⟨w,l,hf,hm,hw,ne,hc⟩
  · exact .inl ⟨l,(h.rf ..).mp hf⟩
  · exact .inr (.inl ⟨(h.res.Writes _).mp hw,(h.res.Writes _).mp hw',(h.co ..).mp hc⟩)
  · exact .inr (.inr ⟨w.val,l,(h.rf ..).mp hf,(h.res.In ..).mp hm,(h.res.Writes _).mp hw,
      mt Subtype.ext ne,(h.co ..).mp hc⟩)

private theorem scPerLoc (hs : G.ScPerLoc) : H.ScPerLoc := by
  intro l S hm ha x loop
  let T : E → Prop := fun e => ∃ u, S u ∧ e = u.val
  refine hs l T ?_ ?_ x.val (Relation.TransGen.lift Subtype.val ?_ x x loop)
  · rintro _ ⟨u,hS,rfl⟩
    simpa only [h.mem,h.res.IsInit,h.res.In] using hm u hS
  · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩ ne
    exact (h.ms ..).mp (ha _ _ hu hv (mt (congrArg Subtype.val) ne))
  · rintro u v ⟨hu,hv,he⟩
    exact ⟨⟨_,hu,rfl⟩,⟨_,hv,rfl⟩,he.imp h.res.po.mp h.com⟩

/-- Admission is inherited by a restriction closed under earlier thread events and
reads-from. The type of the restricted execution accounts for the other event references. -/
theorem admitted (ha : G.Admitted) : H.Admitted := by
  refine ⟨h.wf ha.wf,?_,h.waitSat ha.waitsSatisfied,?_,?_,⟨?_,?_⟩,?_,?_,h.scPerLoc ha.scPerLoc⟩
  · intro w hw hi hd
    exact ha.noThinAir w.val ((h.res.Writes _).mp hw) (mt (h.res.IsInit _).mpr hi)
      (Relation.TransGen.lift Subtype.val (fun _ _ => h.dep) _ _ hd)
  · intro a b na nb hc he
    simp only [IsNc,h.res.own_iff] at na nb
    exact ha.cohCause _ _ na nb (h.com hc) (h.cause he)
  · exact fun x hi hb => ha.baseAcyclic _ (mt (h.res.IsInit _).mpr hi) (h.base hb)
  · exact fun x hb => ha.time.1 x.val (h.before hb)
  · exact fun w l r hf hi hb => ha.time.2 _ _ _ ((h.rf ..).mp hf) (mt (h.res.IsInit _).mpr hi) (h.before hb)
  · intro w l r hf hr hw
    obtain ⟨hc,hs⟩ := ha.atomicity _ _ _ ((h.rf ..).mp hf) ((h.reads _).mp hr) ((h.res.Writes _).mp hw)
    exact ⟨(h.co ..).mpr hc,fun v hv hm nw nr ha hb =>
      hs _ ((h.res.Writes _).mp hv) ((h.res.In ..).mp hm) (mt Subtype.ext nw) (mt Subtype.ext nr)
        ((h.atomic ..).mp ha) ⟨(h.co ..).mp hb.1,(h.co ..).mp hb.2⟩⟩
  · exact fun r w w' l l' ham hf hf' hm hc => ha.singleCopy _ _ _ _ _
      ((h.atomic ..).mp ham) ((h.rf ..).mp hf) ((h.rf ..).mp hf') ((h.res.In ..).mp hm) ((h.co ..).mp hc)

#print axioms admitted

end Closed

end Lachesis.Exec
