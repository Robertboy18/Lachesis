import Proofs.Kit.Realizable.Wave
import Proofs.Kit.Realizable.Footprints

/-!
# Scan results for whole and stopped records

The same labelled scan works at any injective selection whose image is
exactly the performed events. Build the embedding of the old execution
by name and use the last-write invariant at both ends of the scan.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)
open Lachesis.Real

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d}

theorem Same.trans {T E F U : Type} [DecidableEq T]
    {G : Exec (ids T Nat Nat Loc) E} {H : Exec (ids T Nat Nat Loc) F}
    {K : Exec (ids T Nat Nat Loc) U} {e : E} {f : F} {u : U} (h : Same G H e f)
    (g : Same H K f u) : Same G K e u :=
  ⟨g.fp.trans h.fp,g.reads.trans h.reads,g.writes.trans h.writes,g.init.trans h.init,
    g.rv.trans h.rv,g.wv.trans h.wv,g.wait.trans h.wait⟩

theorem Scan.member {M : Mem} {xs : List Effect} (h : Scan d M xs) {x : Effect} (hx : x ∈ xs) :
    ∃ N, x.Ok d N := by
  induction xs generalizing M with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_,h.1⟩
    · exact ih h.2 hx

namespace Wave

variable (w : Wave a)

noncomputable def finalMem := (Timeline.events w.xs).foldl Effect.advance a.memory

theorem answers (scan : Scan d a.memory (Timeline.events w.xs))
    {E : Type} (ι : E → Node w.rs) (inj : Function.Injective ι)
    (all : ∀ e : Node w.rs, w.extended.done w.stop e ↔ ∃ z, ι z = e)
    (H : Exec (ids (Th ℓ) Nat Nat Loc) E)
    (sp : H.space = d.V.spaceOf) (rf : ∀ y z l, H.rf z l y ↔ Gen.Latest H (w.extended.rank ∘ ι) z l y)
    (map : ∀ e, (H.ev e).mapE ι = w.extended.full.ev (ι e)) :
    Answers H ∧ Snapshot H (w.extended.rank ∘ ι) (fun _ => True) w.finalMem := by
  have done (e) := (all (ι e)).mpr ⟨e,rfl⟩
  have liftable (e : Node a.rs) : ∃ z, ι z = w.lift e :=
    (all _).mp ((w.retain e.property).2.2.2 _)
  choose f hf using liftable
  let ρ := w.extended.rank ∘ ι
  have rename : ∀ z, Same H w.extended.full z (ι z) := same_of_rename map
  have same (e) : Same a.full H e (f e) := by
    have h := rename (f e)
    rw [hf] at h
    exact (w.same e).trans h.symm
  have ord (e g) : a.rank e < a.rank g ↔ ρ (f e) < ρ (f g) := by
    change _ ↔ w.extended.rank (ι (f e)) < w.extended.rank (ι (f g))
    rw [hf,hf]
    exact stable (σ := Finish.ord) w.prefixes w.old e.property g.property
  have cover (e) (he : H.IsMemOp e) : e ∈ Set.range f ∨ ∃ x, w.Listed x ∧ (ι e).val = x.1 := by
    have hm : w.extended.full.IsMemOp (ι e) := he.imp (rename e).reads.mpr (rename e).writes.mpr
    rcases w.cover (ι e) (done e) hm with hh | h
    · exact .inl ⟨⟨_,hh⟩,inj (hf _)⟩
    · exact .inr h
  have past (e) (x) (hx : w.Listed x) : ρ (f e) < keyRank w.rs w.key Finish.ord x.1 := by
    rw [show ρ (f e) = w.extended.rank (ι (f e)) from rfl,hf]
    exact w.past hx e
  have late (z) (hz : H.Writes z) (e) (hl : ρ z < ρ (f e)) : ∃ b, z = f b := by
    rcases cover z (.inr hz) with ⟨b,he⟩ | ⟨x,hx,he⟩
    · exact ⟨_,he.symm⟩
    · have eq : ρ z = keyRank w.rs w.key Finish.ord x.1 :=
        congrArg (keyRank w.rs w.key Finish.ord) he
      exact (lt_asymm hl ((past e x hx).trans_eq eq.symm)).elim
  have old := old_answer (G := a.full) (H := H) same sp ord late
    (fun z l y => rf y z l) (fun _ _ _ => Iff.rfl) a.ok
  obtain ⟨ys,eq,pw,mem⟩ := w.ordered
  unfold finalMem
  rw [← eq] at scan ⊢
  refine scan_answers (fun e => (ι e).val) (Subtype.val_injective.comp inj)
    (keyRank w.rs w.key Finish.ord) (fun _ => rfl) rf sp
    ys ?_ pw ?_ ?_ old (a.snapshot.embed same ord) scan
  · intro x hx
    obtain ⟨y,hd,he,hm⟩ := w.occurs ((mem _).mp hx)
    obtain ⟨e,rfl⟩ := (all _).mp hd
    exact ⟨e,he,(rename _).symm.matches hm⟩
  · intro e he
    rcases cover e he with h | ⟨x,hx,h⟩
    · exact .inl h
    · exact .inr ⟨_,(mem _).mpr hx,h⟩
  · rintro _ ⟨e,rfl⟩ x hx
    exact past e x ((mem _).mp hx)

theorem whole_answers (scan : Scan d a.memory (Timeline.events w.xs))
    (whole : w.Whole) :
    Answers w.extended.full ∧ Snapshot w.extended.full w.extended.rank (fun _ => True) w.finalMem :=
  w.answers scan id Function.injective_id
    (fun e => ⟨fun _ => ⟨_,rfl⟩,fun _ => w.done_all whole e⟩)
    w.extended.full rfl (fun _ _ _ => Iff.rfl) (fun _ => mapE_id _)

theorem part_answers (scan : Scan d a.memory (Timeline.events w.xs)) :
    Answers (w.extended.part w.stop) ∧ Snapshot (w.extended.part w.stop)
      (w.extended.rank ∘ Subtype.val) (fun _ => True) w.finalMem :=
  w.answers scan (Subtype.val : {e // w.extended.done w.stop e} → _) Subtype.val_injective
    (fun e => ⟨fun h => ⟨⟨e,h⟩,rfl⟩,fun ⟨z,h⟩ => h ▸ z.property⟩)
    _ rfl (fun _ _ _ => Iff.rfl) (w.extended.performs w.stop).1

end Wave

/-! ## Returning and waiting at the end of a wave

A returning wave can preserve the cut when participants agree on clocks
and every CTA word has the required credit. A nonreturning wave instead
uses only the latest writes of its performed stages. -/

def Grows (a : Cut ℓ d) : Prop :=
  ∃ b : Cut ℓ d, (∀ t, a.rs t <+: b.rs t) ∧ ∃ t, (a.rs t).length < (b.rs t).length

def Faults (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ p : Prefix ℓ d, Answers p.full ∧ ∃ t, ¬Exited ((ℓ.prog d).env t) (p.s t) ∧ (p.s t).fault

def Stuck (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ (p : Prefix ℓ d) (stop : Th ℓ → Nat × Nat), Answers (p.part stop) ∧
    (∃ t, p.Blocked stop t) ∧
    ∀ t, p.Blocked stop t ∨ ((stop t).1 = (p.rs t).length ∧ Exited ((ℓ.prog d).env t) (p.s t))

namespace Wave

variable (w : Wave a)

/-- Every lane moves its clocks forward in step with the rest of its
warp. Any record using a meeting word advances the meeting number. -/
structure Clocks : Prop where
  sync : ∀ t u, a.slot t = a.slot u →
    (w.state t).meets = (w.state u).meets ∧ (w.state t).clu = (w.state u).clu
  mono : ∀ t, (a.s t).meets ≤ (w.state t).meets
  used : ∀ t ∈ w.group, ∀ x ∈ (w.recOf t).own.flatten, ∀ c q n,
    Loc.meet c q n ∈ x.fp → (a.s t).meets < (w.state t).meets

theorem fresh (geo : Layout.Facts ℓ d) (cl : w.Clocks)
    (t : Th ℓ) (n : Nat) (hn : (w.state t).meets ≤ n) (e : Node w.rs)
    (hl : w.extended.full.In e (((ℓ.prog d).env t).meet n)) : w.extended.full.IsInit e := by
  by_cases old : Good a.rs e.val
  · let y : Node a.rs := ⟨e.val,old⟩
    have hs : Same a.full w.extended.full y e := w.same y
    exact hs.init.mpr (a.fresh t n ((cl.mono t).trans hn) y ((hs.mem _).mp hl))
  obtain ⟨name,hg⟩ := e
  cases name with
  | init => exact (old trivial).elim
  | own u i k j =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
    rcases w.own_cases hx with ⟨_,ho⟩ | ⟨_,hu,hm⟩
    · exact (old (Option.isSome_iff_exists.mpr ⟨_,ho⟩)).elim
    have hev : w.extended.full.ev ⟨_,hg⟩ = .own u (u,i) k x := Real.ev_own hg hx
    erw [Exec.In,Exec.fp,hev] at hl
    change Loc.meet t.1 (t.2.val / 32) n ∈ x.fp at hl
    have he := ((proper_record geo (w.on u hu).valid).actions x hm).meet _ _ _ hl
    change Loc.meet _ _ _ = Loc.meet u.1 (u.2.val / 32) (a.s u).meets at he
    obtain ⟨hc,hq,rfl⟩ := Loc.meet.inj he
    have eq := (cl.sync t u (a.slot_iff.mpr ⟨Fin.ext hc,hq⟩)).1
    exact (not_lt_of_ge (eq ▸ hn) (cl.used _ hu x hm _ _ _ hl)).elim
  | unit u i k j =>
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hg
    have hm : ((ℓ.prog d).env t).meet n ∈ b.fp := by
      change (X (ℓ.prog d) w.rs w.extended.rank).In _ _ at hl
      erw [Exec.In,Exec.fp,Real.ev_unit hg hb] at hl
      exact hl
    by_cases hi : i < (a.rs u).length
    · exact (old (by rw [Good,← w.prior_unit hi]; exact hg)).elim
    simp only [unitAt,Option.bind_eq_some_iff] at hb
    obtain ⟨r,hr,bs,hbs,hj⟩ := hb
    obtain ⟨_,hu,rfl⟩ := w.last hr hi
    obtain ⟨_,hd⟩ := (proper_record geo (w.on u hu).valid).unitData bs
      (List.mem_of_getElem? hbs) b (List.mem_of_getElem? hj) _ hm
    exact hd.not_meet.elim

/-- Keep the state and record of the extension available to a proof
that tracks choices along the run, including silent steps. -/
theorem advance (geo : Layout.Facts ℓ d) (scan : Scan d a.memory (Timeline.events w.xs))
    (whole : w.Whole) (cl : w.Clocks) (credit : Cut.Credit ℓ w.finalMem) :
    ∃ b : Cut ℓ d, b.toPrefix = w.extended := by
  obtain ⟨ok,snap⟩ := w.whole_answers scan whole
  exact ⟨⟨w.extended,ok,
    fun t u hc hq => cl.sync t u (a.slot_iff.mpr ⟨hc,hq⟩),w.fresh geo cl,w.finalMem,snap,credit⟩,rfl⟩

theorem longer (nonempty : w.group.Nonempty) (b : Cut ℓ d) (hb : b.toPrefix = w.extended) :
    (∀ t, a.rs t <+: b.rs t) ∧ ∃ t, (a.rs t).length < (b.rs t).length := by
  obtain ⟨t,ht⟩ := nonempty
  refine ⟨?_,t,?_⟩
  · rw [hb]; exact w.prefixes
  rw [hb]
  change _ < (w.rs t).length
  simp [rs,ht]

private theorem thread_map {E : Type} (op : Op Empty .thread) (v : Val) :
    let x := op.mapR (Empty.elim : Empty → E)
    x.blocks = op.blocks ∧ (x.withVal v).answers = (op.withVal v).answers := by
  cases op with
  | read _ u _ => cases u <;> exact ⟨rfl,rfl⟩
  | rmw _ _ b _ =>
    cases b with
    | none => exact ⟨rfl,rfl⟩
    | some u => cases u <;> exact ⟨rfl,rfl⟩
  | _ => exact ⟨rfl,rfl⟩

theorem blocked (snap : Snapshot (w.extended.part w.stop)
    (w.extended.rank ∘ Subtype.val) (fun _ => True) w.finalMem)
    {t : Th ℓ} (ht : t ∈ w.group)
    (st : Stalled d w.finalMem (w.recOf t) (w.stop t).2) : w.extended.Blocked w.stop t := by
  obtain ⟨b,v,hb,blk,ne,read,fail⟩ := st
  have hr : (w.rs t)[(w.stop t).1]? = some (w.recOf t) := w.next ht
  have hx : ownAt w.rs t (w.stop t).1 (w.stop t).2 0 = some (.acc b) := by simp [ownAt,hr,hb]
  have hg : Good w.rs (.own t (w.stop t).1 (w.stop t).2 0) := Option.isSome_iff_exists.mpr ⟨_,hx⟩
  let e : Node w.rs := ⟨_,hg⟩
  have hev : w.extended.full.ev e = .own t (t,(w.stop t).1) (w.stop t).2 (.acc b) := Real.ev_own hg hx
  have hf : w.extended.full.fp e = b.fp := by erw [Exec.fp,hev]; rfl
  refine ⟨⟨e,rfl,?_,by rw [hf]; exact ne,v,?_,?_⟩,?_⟩
  · erw [Exec.blocks,Exec.acc?,hev]
    change (b.op.mapR (Empty.elim : Empty → Node w.rs)).blocks = true
    exact (thread_map b.op v).1.trans blk
  · simp only [Exec.In,hf]
    refine read _ _ rfl ?_ ?_
    · rintro y l ⟨hl,hy,hyl,top⟩
      obtain ⟨z,_,hz,hzl,he,last⟩ := snap l
      rcases last y trivial hy hyl with rfl | lt
      · exact ⟨hl,he⟩
      · exact (not_lt_of_ge (top z hz hzl) lt).elim
    · intro l hl
      obtain ⟨z,_,hz,hzl,_,last⟩ := snap l
      refine ⟨z,hl,hz,hzl,fun y hy hyl => ?_⟩
      rcases last y trivial hy hyl with rfl | lt
      · exact le_rfl
      · exact lt.le
  · erw [Exec.acc?,hev]
    change some (((b.op.mapR (Empty.elim : Empty → Node w.rs)).withVal v).answers) = some false
    congr 1
    exact (thread_map b.op v).2.trans fail
  · intro j hj
    change (ownAt w.rs t (w.stop t).1 (w.stop t).2 j).isSome at hj
    cases j with
    | zero => rfl
    | succ j => simp [ownAt,hr,hb] at hj

theorem stuck (scan : Scan d a.memory (Timeline.events w.xs))
    (nonempty : w.group.Nonempty)
    (all : ∀ t ∈ w.group, Stalled d w.finalMem (w.recOf t) (w.stop t).2)
    (out : ∀ t ∉ w.group, Exited ((ℓ.prog d).env t) (a.s t)) : Stuck ℓ d := by
  obtain ⟨ok,snap⟩ := w.part_answers scan
  obtain ⟨t,ht⟩ := nonempty
  refine ⟨w.extended,w.stop,ok,⟨t,w.blocked snap ht (all t ht)⟩,fun u => ?_⟩
  by_cases hu : u ∈ w.group
  · exact .inl (w.blocked snap hu (all u hu))
  · right
    change (a.rs u).length = (w.rs u).length ∧ Exited _ (w.state u)
    rw [rs,state,ite_eq_right hu,ite_eq_right hu]
    exact ⟨rfl,out u hu⟩

end Wave

end Lachesis.Realizable
