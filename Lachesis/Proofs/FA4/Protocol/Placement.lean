import Proofs.FA4.Protocol.Seed

/-! # The entry barrier separates all initializations from all later uses -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

def entryPt : Point := ⟨0,0,148⟩

def Placement (n t : Nat) (wins : Bool) (p : Point) : Site → Prop
  | .init b count => t < 32 ∧ wins ∧ p.outer = 0 ∧ p.inner = 0 ∧ p.pc < 148 ∧
      Site.entry 0 true p.pc = some (.init b count)
  | .bar 0 count wait m j => p = entryPt ∧ count = 0 ∧ wait = true ∧ m = 0 ∧ j = t
  | .commit .. => t/32 = 12 ∧ 0 < p.outer ∧ p.outer ≤ n ∧ 665 < p.pc
  | _ => entryPt < p

variable {n k t i j pc : Nat} {wins : Bool} {s : Site} {p : Point}

private theorem entry (h : Site.entry t wins pc = some s) :
    Placement n t wins ⟨0,0,pc⟩ s := by
  simp only [Site.entry] at h
  split at h <;> first | contradiction | split at h
  all_goals cases h
  all_goals simp only [Placement,entryPt]
  all_goals first
    | exact ⟨by tauto,by tauto,trivial,trivial,by decide,rfl⟩
    | exact ⟨trivial,trivial,trivial,trivial,trivial⟩
    | exact .inr ⟨rfl,.inr ⟨rfl,by decide⟩⟩

private theorem drain (h : Site.drain n k t wins pc = some s) :
    Placement n t wins ⟨n+1,0,pc⟩ s := by
  simp only [Site.drain] at h
  split at h <;> first | contradiction | split at h
  all_goals cases h
  all_goals exact .inl (Nat.zero_lt_succ _)

private theorem loader (h : Site.loader k i j wins pc = some s) :
    Placement n t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.loader] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals exact .inl (Nat.zero_lt_succ _)

private theorem mma (ht : t/32 = 12) (hi : i+1 ≤ n)
    (h : Site.mma k i j wins pc = some s) : Placement n t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.mma] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals first
    | exact .inl (Nat.zero_lt_succ _)
    | exact ⟨ht,Nat.zero_lt_succ _,hi,by simp⟩

private theorem softmax (h : Site.softmax k i j t wins pc = some s) :
    Placement n t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.softmax] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals try rw [show 3+t/32 = t/32+2+1 by omega]
  all_goals exact .inl (Nat.zero_lt_succ _)

private theorem correction (h : Site.correction k i j t pc = some s) :
    Placement n t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.correction] at h
  split at h <;> cases h
  all_goals try rw [show 3+t/32%4 = t/32%4+2+1 by omega]
  all_goals try rw [show 7+t/32%4 = t/32%4+6+1 by omega]
  all_goals exact .inl (Nat.zero_lt_succ _)

private theorem epilogue (h : Site.epilogue i t pc = some s) :
    Placement n t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.epilogue] at h
  split at h <;> cases h
  all_goals exact .inl (Nat.zero_lt_succ _)

theorem placement (h : siteAt n k t wins p = some s) : Placement n t wins p s := by
  obtain ⟨_|i,j,pc⟩ := p
  · simp only [siteAt,ite_true] at h
    split at h <;> first | contradiction | subst j; exact entry h
  simp only [siteAt,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] at h
  split at h
  · simp only [Site.tile] at h
    split_ifs at h <;> first
      | exact softmax h
      | exact correction h
      | exact mma (by omega) (by assumption) h
      | exact epilogue h
      | exact loader h
  split at h <;> try contradiction
  rename_i he
  obtain ⟨he,rfl⟩ := he
  cases he
  exact drain h

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {u v : Thread ℓ} {p' : Point} {b m seat : Nat}

theorem Label.entry (f : Profile ℓ runs) (u : Thread ℓ) (ht : u.2.val < 512) :
    Label f u entryPt (.bar 0 0 true 0 u.2.val) := by
  simp [Label,siteAt,entryPt,Site.entry,ht]

theorem Label.entry_send (hl : Label f u p s) (hs : s.sends = some (.bar 0,m,seat)) :
    p = entryPt ∧ m = 0 ∧ seat = u.2.val := by
  have h := placement hl
  cases s <;> simp [Site.sends] at hs
  obtain ⟨rfl,rfl,rfl⟩ := hs
  exact ⟨h.1,h.2.2.2.1,h.2.2.2.2⟩

theorem Label.mb_later (hl : Label f u p s) (hs : s.word = .mb b)
    (hn : ∀ n, s ≠ .init b n) : entryPt < p := by
  have h := placement hl
  cases s <;> simp [Site.word] at hs <;> try exact h
  · subst b; exact (hn _ rfl).elim
  · exact .inl h.2.1

theorem Label.init (hl : Label f u p (.init b n)) :
    u.2.val < 32 ∧ f.wins u ∧ p.outer = 0 ∧ p.inner = 0 ∧ p.pc < 148 ∧
    Site.entry 0 true p.pc = some (.init b n) := placement hl

private theorem entryTable :
    (∀ x : Fin 30, ∃ i : Fin 148,
      Site.entry 0 true i.val = some (.init (8*x.val) (Word.count (8*x.val)))) ∧
    (∀ i j : Fin 148, i ≠ j → (Site.entry 0 true i.val).isSome →
      Site.entry 0 true i.val ≠ Site.entry 0 true j.val) := by native_decide

theorem Label.init_unique (hl : Label f u p (.init b n)) (hl' : Label f v p' (.init b k))
    (hc : u.1 = v.1) : u = v ∧ p = p' := by
  obtain ⟨ht,hw,ho,hi,hp,he⟩ := hl.init
  obtain ⟨ht',hw',ho',hi',hp',he'⟩ := hl'.init
  have heq : n = k := (show n = Word.count b from hl.shape.2).trans
    (show k = Word.count b from hl'.shape.2).symm
  subst k
  have h : p.pc = p'.pc := by
    by_contra hn
    exact entryTable.2 ⟨_,hp⟩ ⟨_,hp'⟩ (fun he => hn (congrArg Fin.val he))
      (by simp [he]) (he.trans he'.symm)
  refine ⟨f.winner hw hw' hc (by omega),?_⟩
  cases p; cases p'
  simp_all only

theorem init_exists (f : Profile ℓ runs) (c : Fin ℓ.nctas) (ht : ℓ.nthreads = 512)
    (hw : (Word.mb b).Valid) :
    ∃ u : Thread ℓ, ∃ p, u.1 = c ∧ Label f u p (.init b (Word.count b)) ∧ p < entryPt := by
  obtain ⟨u,⟨hc,hwarp,hwins⟩,_⟩ := f.unique (c,⟨0,by omega⟩)
  change u.2.val/32 = 0/32 at hwarp
  change b%8 = 0 ∧ b < 240 at hw
  obtain ⟨i,hi⟩ := entryTable.1 ⟨b/8,by omega⟩
  change Site.entry 0 true i.val = some (.init (8*(b/8)) _) at hi
  rw [show 8*(b/8) = b by omega] at hi
  refine ⟨u,⟨0,0,i.val⟩,hc,?_,.inr ⟨rfl,.inr ⟨rfl,i.isLt⟩⟩⟩
  change Site.entry u.2.val (f.wins u) i.val = _
  have hi' := i.isLt
  simp only [Site.entry] at hi ⊢
  split at hi <;> try contradiction
  all_goals simp [show u.2.val < 32 by omega,hwins] at hi ⊢
  all_goals exact hi

end Lachesis.FA4.Protocol
