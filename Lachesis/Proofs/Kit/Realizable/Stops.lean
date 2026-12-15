import Proofs.Kit.Realizable.Admission

/-!
# Admitting the performed stages and exhibiting a hang

A stopped thread supplies the one failed condition at the first unperformed
stage. These steps and the closed issued work suffice for D-FAIR.
-/

namespace Lachesis.Realizable

open Front Exec List
open Finish (Th)
open Lachesis.Real

variable {ℓ : KLaunch} {d : KDecoded}

namespace Prefix

variable (p : Prefix ℓ d)

theorem sound (ok : Answers p.full) : (ℓ.prog d).Runs p.rs ∧
    ∃ (E : Type) (G : Exec (ids (Th ℓ) Nat Nat Loc) E), (ℓ.prog d).Executes p.rs G ∧ G.Admitted :=
  ⟨p.runs, _, byRank p.full p.rank, p.executes,
    (p.ranked_on id Function.injective_id (fun _ => ⟨_,rfl⟩) (fun _ => mapE_id _) ok).admitted⟩

end Prefix

def initial (ℓ : KLaunch) (d : KDecoded) : Cut ℓ d := by
  let p : Prefix ℓ d := {
    rs := fun _ => [], s := fun t => ((ℓ.prog d).env t).start
    run := fun _ => rfl
    met := by simp [Prog.Met,ownAt]
    failed := by simp [ownAt]
    key := fun _ _ _ _ => 0
    mono := fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl }
  have hi (w : Node p.rs) : ∃ l, w = ⟨.init l,trivial⟩ := by
    obtain ⟨n,hn⟩ := w
    cases n with
    | init l => exact ⟨l,rfl⟩
    | own | unit => simp [Good,p,ownAt,unitAt] at hn
  refine ⟨p, ⟨?_,?_⟩, fun _ _ _ _ => ⟨rfl,rfl⟩, ?_, fun l => ([l],(ℓ.prog d).init l), ?_,
    fun _ _ => ⟨⟨0,0,0⟩,rfl,rfl,.inl rfl⟩⟩
  · intro r y hy
    obtain ⟨l,rfl⟩ := hi r
    cases hy
  · intro r _ h
    obtain ⟨l,rfl⟩ := hi r
    exact (h ⟨l,_,rfl⟩).elim
  · intro _ _ _ e _
    obtain ⟨l,rfl⟩ := hi e
    exact ⟨l,_,rfl⟩
  · intro l
    refine ⟨⟨.init l,trivial⟩,trivial,trivial,List.mem_singleton_self l,rfl,?_⟩
    intro z _ _ hl
    obtain ⟨k,rfl⟩ := hi z
    obtain rfl := Real.fp_init (P := ℓ.prog d) (ρ := p.rank) hl
    exact .inl rfl

namespace Prefix

variable (p : Prefix ℓ d) (stop : Th ℓ → Nat × Nat)

/-- Keep strictly earlier stages of each thread and exactly the work
they issue. Each stop names the first blocked stage or the end. -/
def done (e : Node p.rs) : Prop :=
  match e.1 with
  | .init _ => True
  | .own t i k _ => i < (stop t).1 ∨ (i = (stop t).1 ∧ k < (stop t).2)
  | .unit t i _ _ => i < (stop t).1 ∨ (i = (stop t).1 ∧ 0 < (stop t).2)

noncomputable def part :=
  Real.On (ℓ.prog d) p.rs (Subtype.val : {e // p.done stop e} → _) (p.rank ∘ Subtype.val)

theorem unit_done {u i : Node p.rs} (hu : p.full.issueOf u = some i) :
    p.done stop u ↔ p.done stop i := by
  obtain ⟨b,hb⟩ := Real.unitOf_some hu
  obtain ⟨t,n,a,j,h,_,rfl,_,hi,_⟩ := Real.unit_node (fun t => closed (p.run t)) hb
  simp only [done,hi]

theorem po_done {a b : Node p.rs} (ha : p.full.po a b) (hb : p.done stop b) : p.done stop a := by
  obtain ⟨t,i,k,_,i',k',_,h,h',_⟩ := po_pos ha
  simp only [done,h,h'] at hb ⊢
  omega

theorem before {a b : Node p.rs} (ha : p.full.Enables a b) (hb : p.done stop b) : p.done stop a := by
  rcases ha with ⟨_,h,_⟩ | h | ⟨⟨_,⟨⟨i,h,h'⟩,_⟩ | ⟨_,j,c,⟨hj,_⟩,hr⟩⟩,_⟩
  · exact p.po_done stop h hb
  · exact (p.unit_done stop h).mp hb
  · exact (p.unit_done stop h).mpr ((p.unit_done stop h').mp hb)
  · apply (p.unit_done stop hj).mpr
    unfold TrackedByArm at hr
    split at hr <;> try contradiction
    all_goals try exact p.po_done stop hr.1 hb
    rename_i i op he
    have hi : p.full.issueOf b = some i := by simp [Exec.issueOf,he]
    exact p.po_done stop hr.2.1 ((p.unit_done stop hi).mp hb)

theorem performs : p.full.RestrictsTo (p.done stop) (p.part stop) := by
  apply Real.performs
  intro e i b hd he
  have hi : p.full.issueOf e = some i := by simp [full,Exec.issueOf,he]
  refine ⟨(p.unit_done stop hi).mp hd, ?_⟩
  rintro fp s rfl
  obtain ⟨t,n,u,j,h,⟨fp',o⟩,rfl,_,_,ho⟩ := Real.unit_node (fun t => closed (p.run t)) he
  cases o <;> simp only [Op.mapR,Access.mk.injEq,reduceCtorEq,and_false] at ho
  obtain ⟨_,ho⟩ := ho
  have hs := Op.copy.inj ho
  simp only [done,hs] at hd ⊢
  exact hd

theorem admit_part (ok : Answers (p.part stop)) :
    (byRank (p.part stop) (p.rank ∘ Subtype.val)).Admitted :=
  (p.ranked_on Subtype.val Subtype.val_injective (fun l => ⟨⟨⟨.init l,trivial⟩, trivial⟩,rfl⟩)
    (p.performs stop).1 ok).admitted

/-- A failed final read, directly at the greatest rank of each location.
There is no assumption that the pending record can finish. -/
def fails (b : Node p.rs) : Prop :=
  p.full.fp b ≠ [] ∧ ∃ v, (p.part stop).Returns
    (fun w l => p.full.In b l ∧ (p.part stop).Writes w ∧ (p.part stop).In w l ∧
      ∀ z, (p.part stop).Writes z → (p.part stop).In z l → p.rank z.val ≤ p.rank w.val)
    (p.full.fp b) v ∧ ((p.full.acc? b).map fun a => (a.2.withVal v).answers) = some false

theorem hang (ok : Answers (p.part stop))
    (later : ∀ e, p.full.IsThread e → ¬p.done stop e →
      ∃ b, p.full.WaitsAt (p.done stop) b ∧ (b = e ∨ p.full.po b e))
    (stopped : ∃ e, p.full.IsThread e ∧ ¬p.done stop e)
    (blocked : ∀ b, p.full.WaitsAt (p.done stop) b → p.fails stop b)
    (out : ∀ t, (∀ e, p.full.thOf e = some t → p.done stop e) → Exited ((ℓ.prog d).env t) (p.s t)) :
    (ℓ.prog d).Hangs := by
  refine ⟨p.rs,p.runs,_,p.full,p.done stop,p.executes,?_,fun t => ⟨_,p.run t,fun h => .inl (out t h)⟩⟩
  refine ⟨?_,fun _ _ hd hw => p.before stop hw hd,fun _ _ hd hu => (p.unit_done stop hu).mpr hd,
    later,stopped,byRank (p.part stop) (p.rank ∘ Subtype.val),p.performs stop,p.admit_part stop ok,?_⟩
  · intro e he
    obtain ⟨l,he⟩ := Real.On.isInit he
    change e = _ at he
    subst e
    trivial
  intro b hb
  obtain ⟨hne,v,hv,hf⟩ := blocked b hb
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ hne
  let z : {e // p.done stop e} := ⟨⟨.init l,trivial⟩,trivial⟩
  have hz : (p.part stop).ev z = .init l ((ℓ.prog d).init l) := rfl
  have hw := Gen.of_init hz
  right
  refine ⟨⟨z,l,hw.2.1,hw.2.2,hl⟩,v,?_,hf⟩
  have eq : (fun w l => p.full.In b l ∧ (p.part stop).Writes w ∧ (p.part stop).In w l ∧
      ∀ z, (p.part stop).Writes z → (p.part stop).In z l → ¬(p.part stop).co w z) =
      (fun w l => p.full.In b l ∧ (p.part stop).Writes w ∧ (p.part stop).In w l ∧
      ∀ z, (p.part stop).Writes z → (p.part stop).In z l → p.rank z.val ≤ p.rank w.val) := by
    funext w m
    apply propext
    refine and_congr_right fun _ => and_congr_right fun hw => and_congr_right fun hm => ?_
    exact ⟨fun hn u hu hl => le_of_not_gt (fun ht => hn u hu hl ⟨hw,hu,⟨m,hm,hl⟩,ht⟩),
      fun hn u hu hl hco => not_lt_of_ge (hn u hu hl) hco.2.2.2⟩
  rw [← eq] at hv
  exact hv

/-- At the first unperformed stage, exactly one thread event, a
condition that fails on the final values. -/
structure Blocked (t : Th ℓ) : Prop where
  wait : ∃ b : Node p.rs, b.1 = .own t (stop t).1 (stop t).2 0 ∧
    p.full.blocks b ∧ p.fails stop b
  alone : ∀ j, Good p.rs (.own t (stop t).1 (stop t).2 j) → j = 0

theorem first {t : Th ℓ} {b : Node p.rs} (hn : b.1 = .own t (stop t).1 (stop t).2 0)
    (hw : p.full.blocks b) : p.full.WaitsAt (p.done stop) b ∧ p.full.thOf b = some t := by
  have hg : Good p.rs (.own t (stop t).1 (stop t).2 0) := hn ▸ b.2
  have hb : b = ⟨_,hg⟩ := Subtype.ext hn
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
  have he : p.full.ev b = .own t (t,(stop t).1) (stop t).2 x := hb ▸ Real.ev_own hg hx
  refine ⟨⟨⟨_,_,_,_,he⟩,by simp [done,hn],hw,?_⟩,by simp [Exec.thOf,he]⟩
  intro e hpo
  obtain ⟨u,i,k,j,i',k',j',h1,h2,hlt⟩ := po_pos hpo
  rw [hn] at h2
  cases h2
  simp only [done,h1]
  exact hlt

/-- A local criterion on each thread suffices for a hang. No one needs
to prove facts on units, or on all WaitsAt, for each kind of wait. -/
theorem at_stops (ok : Answers (p.part stop))
    (someWait : ∃ t, p.Blocked stop t)
    (each : ∀ t, p.Blocked stop t ∨
      ((stop t).1 = (p.rs t).length ∧ Exited ((ℓ.prog d).env t) (p.s t))) :
    (ℓ.prog d).Hangs := by
  have later : ∀ e, p.full.IsThread e → ¬p.done stop e →
      ∃ b, p.full.WaitsAt (p.done stop) b ∧ (b = e ∨ p.full.po b e) ∧ p.fails stop b := by
    rintro ⟨n,hg⟩ ⟨u,r,k,y,he⟩ hn
    cases n with
    | init => cases he
    | unit t i j q =>
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
      rw [full,Real.ev_unit hg hx] at he
      cases he
    | own t i z j =>
      simp only [done] at hn
      rcases each t with h | ⟨ho,_⟩
      · obtain ⟨b,hb,hw,hf⟩ := h.wait
        refine ⟨b,(p.first stop hb hw).1,?_,hf⟩
        by_cases atStop : i = (stop t).1 ∧ z = (stop t).2
        · obtain ⟨rfl,rfl⟩ := atStop
          left
          apply Subtype.ext
          exact hb.trans (congrArg (Name.own t (stop t).1 (stop t).2) (h.alone j hg).symm)
        right
        obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
        have hbg : Good p.rs (.own t (stop t).1 (stop t).2 0) := hb ▸ b.2
        have hb' : b = ⟨_,hbg⟩ := Subtype.ext hb
        obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hbg
        refine ⟨t,_,_,_,_,_,_,hb' ▸ Real.ev_own hbg hw,Real.ev_own hg hx,?_⟩
        change (t = t ∧ (stop t).1 < i) ∨ ((t, (stop t).1) = (t,i) ∧ (stop t).2 < z)
        simp only [Prod.mk.injEq, true_and,eq_self]
        omega
      · obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hg
        simp only [ownAt, Option.bind_eq_some_iff] at hx
        obtain ⟨r,hr,_⟩ := hx
        exact (hn (.inl (by rw [ho]; exact (List.getElem?_eq_some_iff.mp hr).1))).elim
  refine p.hang stop ok (fun e he hn => ?_) ?_ ?_ ?_
  · obtain ⟨b,hb,h,_⟩ := later e he hn
    exact ⟨b,hb,h⟩
  · obtain ⟨t,h⟩ := someWait
    obtain ⟨b,hb,hw,_⟩ := h.wait
    have hh := (p.first stop hb hw).1
    exact ⟨b,hh.1,hh.2.1⟩
  · intro e he
    obtain ⟨b,hb,rfl | h,hf⟩ := later e he.1 he.2.1
    · exact hf
    · exact (hb.2.1 (he.2.2.2 _ h)).elim
  · intro t all
    rcases each t with h | ⟨_,ho⟩
    · obtain ⟨b,hb,hw,_⟩ := h.wait
      have hh := p.first stop hb hw
      exact (hh.1.2.1 (all _ hh.2)).elim
    · exact ho

end Prefix

end Lachesis.Realizable
