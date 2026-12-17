import Proofs.Exist.Base

/-!
# Extending Met by one simultaneous set of offers

Use the actual launch lane and meeting slot. Any subset can offer,
and the arguments can differ, as they do at a shuffle. The same lemma
serves a whole successful step, a meeting that faults and a stalled one.
-/

namespace Lachesis.Exist.Cut

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu]
  [DecidableEq L] [DecidableEq R] [Inhabited Cta] [Inhabited Clu] [Inhabited L] [Fintype Th]
  {P : Prog Th Cta Clu L R} (a : Cut P) (offers : Th → Option Offer)

def slot (t : Th) := (P.env t).meet (a.s t).meets

theorem no_offer (t u : Th) (i k j : Nat) (x : Offer) (ins : Offers) :
    ownAt a.rs u i k j ≠ some (.meet (a.slot t) x ins) := by
  intro h
  obtain ⟨_,_,_,_,bad⟩ := a.fresh t _ le_rfl _ _ _ _ _ h (List.mem_singleton_self _)
  cases bad

theorem unique {t u : Th} (h : a.slot t = a.slot u)
    (hl : (P.env t).lane = (P.env u).lane) : t = u := by
  obtain ⟨_,he,hw⟩ := (a.fit.meets t u _ _).mp h
  apply a.fit.places t u he
  simp only [Env.lane,Fin.ext_iff] at hl
  omega

open Classical in
noncomputable def gather (l : L) : Offers := fun q =>
  if h : ∃ t, a.slot t = l ∧ (P.env t).lane = q then offers h.choose else none

theorem gather_iff {l : L} {q : Fin 32} {o : Offer} :
    a.gather offers l q = some o ↔
      ∃ t, a.slot t = l ∧ (P.env t).lane = q ∧ offers t = some o := by
  unfold gather
  split
  · rename_i h
    exact ⟨fun he => ⟨_,h.choose_spec.1,h.choose_spec.2,he⟩,fun ⟨t,ht,hl,ho⟩ =>
      (congrArg offers (a.unique (h.choose_spec.1.trans ht.symm) (h.choose_spec.2.trans hl.symm))).trans ho⟩
  · rename_i h
    exact ⟨fun e => (by cases e),fun ⟨t,ht,hl,_⟩ => (h ⟨t,ht,hl⟩).elim⟩

/-- The new records have exactly their announced offers, at the next
slot of their own thread, and every old offer is preserved. -/
theorem met_append {rs : Th → List (StepOut L)}
    (step : ∀ t l o y,
      (∃ i k j, ownAt rs t i k j = some (.meet l o y)) ↔
        (∃ i k j, ownAt a.rs t i k j = some (.meet l o y)) ∨
        a.slot t = l ∧ offers t = some o ∧ y = a.gather offers l) :
    P.Met rs := by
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

theorem slot_iff (a : Cut P) {t u : Th} :
    a.slot t = a.slot u ↔ Warp P t u :=
  ⟨fun h => ((a.fit.meets _ _ _ _).mp h).2,
   fun h => (a.fit.meets _ _ _ _).mpr ⟨(a.clocks t u h).1,h⟩⟩

theorem sync (a : Cut P) {t u : Th} (h : a.slot t = a.slot u) :
    (a.s t).meets = (a.s u).meets ∧ (a.s t).clu = (a.s u).clu :=
  a.clocks _ _ (a.slot_iff.mp h)

#print axioms met_append

end Lachesis.Exist.Cut
