import Proofs.Kit.Realizable.Base

/-!
# Extending Met by one simultaneous set of offers

Use the actual launch lane and meeting slot. Any subset can offer,
and the arguments can differ, as they do at a shuffle. The same lemma
serves a whole successful step, a meeting that faults and a stalled one.
-/

namespace Lachesis.Realizable.Cut

open Front
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded} (a : Cut ℓ d) (offers : Th ℓ → Option Offer)

def slot (t : Th ℓ) := ((ℓ.prog d).env t).meet (a.s t).meets

theorem no_offer (t u : Th ℓ) (i k j : Nat) (x : Offer) (ins : Offers) :
    ownAt a.rs u i k j ≠ some (.meet (a.slot t) x ins) := by
  intro h
  let e : Real.Node a.rs := ⟨.own u i k j,Option.isSome_iff_exists.mpr ⟨_,h⟩⟩
  have hev : a.full.ev e = .own u (u,i) k (.meet (a.slot t) x ins) := Real.ev_own e.2 h
  have hin : a.full.In e (a.slot t) := by rw [Exec.In,Exec.fp,hev]; exact List.mem_singleton_self _
  obtain ⟨_,_,hi⟩ := a.fresh t _ le_rfl e hin
  rw [hev] at hi
  cases hi

theorem unique {t u : Th ℓ} (h : a.slot t = a.slot u)
    (hl : ((ℓ.prog d).env t).lane = ((ℓ.prog d).env u).lane) : t = u := by
  simp only [slot,KLaunch.prog,KLaunch.env,Front.threadEnv,Loc.meet.injEq] at h
  simp only [KLaunch.prog,KLaunch.env,Front.threadEnv,Env.lane, Fin.ext_iff] at hl
  exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))

open Classical in
noncomputable def gather (l : Loc) : Offers := fun q =>
  if h : ∃ t, a.slot t = l ∧ ((ℓ.prog d).env t).lane = q then offers h.choose else none

theorem gather_iff {l : Loc} {q : Fin 32} {o : Offer} :
    a.gather offers l q = some o ↔
      ∃ t, a.slot t = l ∧ ((ℓ.prog d).env t).lane = q ∧ offers t = some o := by
  unfold gather
  split
  · rename_i h
    exact ⟨fun he => ⟨_,h.choose_spec.1,h.choose_spec.2,he⟩,fun ⟨t,ht,hl,ho⟩ =>
      (congrArg offers (a.unique (h.choose_spec.1.trans ht.symm) (h.choose_spec.2.trans hl.symm))).trans ho⟩
  · rename_i h
    exact ⟨fun e => (by cases e),fun ⟨t,ht,hl,_⟩ => (h ⟨t,ht,hl⟩).elim⟩

/-- The new records have exactly their announced offers, at the next
slot of their own thread, and every old offer is preserved. -/
theorem met_append {rs : Th ℓ → List (StepOut Loc)}
    (step : ∀ t l o y,
      (∃ i k j, ownAt rs t i k j = some (.meet l o y)) ↔
        (∃ i k j, ownAt a.rs t i k j = some (.meet l o y)) ∨
        a.slot t = l ∧ offers t = some o ∧ y = a.gather offers l) :
    (ℓ.prog d).Met rs := by
  intro t i k j l o y h q v
  rcases (step t l o y).mp ⟨i,k,j,h⟩ with ⟨i',k',j',hold⟩ | ⟨ht,_,rfl⟩
  · rw [a.met _ _ _ _ _ _ _ hold]
    constructor
    · rintro ⟨u,m,n,r,y',h',hl⟩
      obtain ⟨m',n',r',h''⟩ := (step u l v y').mpr (.inl ⟨m,n,r,h'⟩)
      exact ⟨u,m',n',r',y',h'',hl⟩
    · rintro ⟨u,m,n,r,y',h',hl⟩
      rcases (step u l v y').mp ⟨m,n,r,h'⟩ with ⟨m',n',r',h''⟩ | ⟨he,_⟩
      · exact ⟨u,m',n',r',y',h'',hl⟩
      · subst l
        exact (a.no_offer u t i' k' j' o y hold).elim
  · rw [gather_iff]
    constructor
    · rintro ⟨u,hu,hl,hv⟩
      obtain ⟨m,n,r,h'⟩ := (step u l v _).mpr (.inr ⟨hu,hv,rfl⟩)
      exact ⟨u,m,n,r,_,h',hl⟩
    · rintro ⟨u,m,n,r,y',h',hl⟩
      rcases (step u l v y').mp ⟨m,n,r,h'⟩ with ⟨m',n',r',h''⟩ | ⟨he,hv,_⟩
      · subst l
        exact (a.no_offer t u m' n' r' v y' h'').elim
      · exact ⟨u,he,hl,hv⟩

theorem slot_iff (a : Cut ℓ d) {t u : Th ℓ} :
    a.slot t = a.slot u ↔ t.1 = u.1 ∧ t.2.val / 32 = u.2.val / 32 := by
  simp only [Cut.slot,KLaunch.prog,KLaunch.env,Front.threadEnv,Loc.meet.injEq,← Fin.ext_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,(a.clocks _ _ h.1 h.2).1⟩⟩

theorem sync (a : Cut ℓ d) {t u : Th ℓ} (h : a.slot t = a.slot u) :
    (a.s t).meets = (a.s u).meets ∧ (a.s t).clu = (a.s u).clu :=
  a.clocks _ _ ((a.slot_iff).mp h).1 ((a.slot_iff).mp h).2

#print axioms met_append

end Lachesis.Realizable.Cut
