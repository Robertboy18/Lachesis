import Proofs.Kit.Realizable.WaveEnd
import Proofs.Kit.Realizable.Single
import Proofs.Kit.Realizable.PollAction

/-!
# Serving one independent instruction or returning poll

Data accesses leave the reserved words unchanged. The stage decomposition
of a whole record therefore gives a one-thread extension with the same
meeting clocks and all the old CTA credit.
-/

namespace Lachesis.Realizable

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} {a : Cut ℓ d}

theorem outside (M : Mem) {l : Loc} (ys : List Effect) (h : ∀ x ∈ ys, l ∉ x.fp) :
    ys.foldl Effect.advance M l = M l := by
  induction ys generalizing M with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons,ih _ (fun x hx => h x (List.mem_cons_of_mem y hx))]
    unfold Effect.advance
    cases y.wv with
    | none => rfl
    | some v => exact ite_eq_right (h _ List.mem_cons_self)

private theorem data_step {r : StepOut Loc}
    (own : ∀ x ∈ r.own.flatten, ∀ l ∈ x.fp, ∃ w, Layout.Data w l)
    (unit : ∀ bs ∈ r.unit, ∀ b ∈ bs, ∀ l ∈ b.fp, ∃ w, Layout.Data w l)
    (x : Effect) (h : x ∈ steps r) (l : Loc) (hl : l ∈ x.fp) :
    ∃ w, Layout.Data w l := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨bs,hbs,h⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    exact unit _ hbs _ (mem_byTier.mp hb) l hl
  · obtain ⟨y,hy,he⟩ := List.mem_filterMap.mp h
    cases y <;> simp only [ownStep,reduceCtorEq,Option.some.injEq] at he
    subst x
    exact own _ hy _ hl

theorem one (geo : Layout.Facts ℓ d) {t : Th ℓ} {r : StepOut Loc} {z : TState Reg}
    (valid : Valid ((ℓ.prog d).env t) (a.s t) r z)
    (serial : Serial d a.memory r) (meets : z.meets = (a.s t).meets)
    (clu : z.clu = (a.s t).clu) (noMeet : ∀ l o y, Ev.meet l o y ∉ r.own.flatten)
    (data : ∀ x ∈ r.own.flatten, ∀ l ∈ x.fp, ∃ w, Layout.Data w l)
    (failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → n = 0) :
    ∃ (w : Wave a) (b : Cut ℓ d), b.toPrefix = w.extended ∧
      w.group = {t} ∧ w.dest t = z := by
  have posted : Posted a (fun _ => none) t r z :=
    ⟨valid,fun l o y => by simp [noMeet],failed⟩
  let w : Wave a := {
    group := {t}
    recOf := fun _ => r
    dest := fun _ => z
    offers := fun _ => none
    xs := Timeline.atThread t (stages r)
    on := fun u hu => by obtain rfl := Finset.mem_singleton.mp hu; exact posted
    off := fun _ _ => rfl
    frames := fun u hu => by
      obtain rfl := Finset.mem_singleton.mp hu
      rw [Timeline.column_at,ite_eq_left rfl]
    quiet := fun u hu => by
      rw [Timeline.column_at,ite_eq_right (Ne.symm (Finset.notMem_singleton.mp hu))] }
  have whole : w.Whole := by
    intro u hu
    obtain rfl := Finset.mem_singleton.mp hu
    exact (Timeline.column_at _ _ _).trans (ite_eq_left rfl)
  have eq : Timeline.events w.xs = steps r :=
    (Timeline.events_at t (stages r)).trans (stages_flatten ⟨valid.issueAlone,sourced valid⟩)
  have scan : Scan d a.memory (Timeline.events w.xs) := eq.symm ▸ serial
  have unchanged (u : Th ℓ) : (w.state u).meets = (a.s u).meets ∧
      (w.state u).clu = (a.s u).clu := by
    by_cases hu : u = t
    · subst u
      simp only [Wave.state,w,Finset.mem_singleton,ite_true]
      exact ⟨meets,clu⟩
    · simp [Wave.state,w,hu]
  have cl : w.Clocks := by
    constructor
    · intro u v h
      rw [(unchanged u).1,(unchanged u).2,(unchanged v).1,(unchanged v).2]
      exact a.sync h
    · exact fun u => (unchanged u).1.ge
    · intro u _ x hx c q n hl
      obtain ⟨_,h⟩ := data x hx _ hl
      exact h.not_meet.elim
  have credit : Cut.Credit ℓ w.finalMem := by
    intro c b
    unfold Wave.finalMem
    rw [eq,outside _ _ (fun x hx h => ?_)]
    · exact a.credit c b
    · obtain ⟨_,hh⟩ := data_step data (proper_record geo valid).unitData x hx _ h
      exact hh.not_bar
  obtain ⟨b,hb⟩ := w.advance geo scan whole cl credit
  exact ⟨w,b,hb,rfl,rfl⟩

theorem polled (geo : Layout.Facts ℓ d) {t : Th ℓ} {r : StepOut Loc} {z : TState Reg}
    (h : Polled ((ℓ.prog d).env t) (a.s t) r z) (serial : Serial d a.memory r) :
    ∃ (w : Wave a) (b : Cut ℓ d), b.toPrefix = w.extended ∧
      w.group = {t} ∧ w.dest t = z := by
  have no : ∀ l o y, Ev.meet l o y ∉ r.own.flatten := by
    intro l o y hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction
  have data : ∀ x ∈ r.own.flatten, ∀ l ∈ x.fp, ∃ w, Layout.Data w l := by
    intro x hx l hl
    obtain ⟨b,rfl,hb⟩ := h.own _ hx
    exact ⟨.sp .shared,hb l hl⟩
  have failed : ∀ n, Ev.issue (.tryCancel n) ∈ r.own.flatten → n = 0 := by
    intro n hx
    obtain ⟨_,e,_⟩ := h.own _ hx
    contradiction
  exact one geo h.valid serial h.meets h.clu no data failed

/-- A nonblocking step extends the cut, including tensor copies with
out-of-bounds fills and failed try_cancel operations. -/
theorem ordinary (geo : Layout.Facts ℓ d) (a : Cut ℓ d)
    {t : Th ℓ} {g : Guard Reg} {i : Instr Reg}
    (line : ((ℓ.prog d).env t).code[(a.s t).pc]? = some (g,i))
    (off : g.eval ((ℓ.prog d).env t) (a.s t) = some false ∨ independent i)
    {r s} (choice : Valid ((ℓ.prog d).env t) (a.s t) r s) :
    Grows a := by
  obtain ⟨u,z,hv,hs,ht,hc,hw,hf⟩ := Single.replay geo (a.memory_ok geo) line off choice
  obtain ⟨w,b,hb,hg,-⟩ :=
    one geo hv hs ht hc (fun _ _ _ h => hw.actions _ h) (fun x hx => (hw.actions x hx).data) hf
  exact ⟨b,w.longer ⟨t,by rw [hg]; simp⟩ b hb⟩

#print axioms ordinary

end Lachesis.Realizable
