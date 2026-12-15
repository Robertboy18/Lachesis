import Proofs.Kit.Real

/-!
# Key comparisons survive an append

The size of Real's encoding changes with the runs. Its two stored order
digits, the key and thread, do not. Position comparison is independent
of the radices, also for two unit events after the same issuer.
-/

namespace Lachesis.Realizable

open Lachesis.Real List

variable {T L : Type} [Fintype T] [DecidableEq T] [DecidableEq L] [Inhabited L]
    {rs us : T → List (StepOut L)} {k k' : T → Nat → Nat → Nat → Nat}
    {σ : T → Fin (Fintype.card T)}

private theorem prior {α : Type} {l r : List α} {i : Nat} {x : α}
    (h : l <+: r) (he : l[i]? = some x) : r[i]? = some x := by
  obtain ⟨z,rfl⟩ := h
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]

omit [Fintype T] [DecidableEq T] [DecidableEq L] [Inhabited L] in
private theorem prior_own (h : ∀ t, rs t <+: us t) {t : T} {i p j : Nat} {x : Ev L}
    (hx : ownAt rs t i p j = some x) : i < (rs t).length ∧ ownAt us t i p j = some x := by
  simp only [ownAt,Option.bind_eq_some_iff] at hx ⊢
  obtain ⟨r,hr,hx⟩ := hx
  exact ⟨(List.getElem?_eq_some_iff.mp hr).1,r,prior (h t) hr,hx⟩

omit [Fintype T] [DecidableEq T] [DecidableEq L] [Inhabited L] in
private theorem prior_unit (h : ∀ t, rs t <+: us t) {t : T} {i p j : Nat} {x : Access L Nat .unit}
    (hx : unitAt rs t i p j = some x) : i < (rs t).length ∧ unitAt us t i p j = some x := by
  simp only [unitAt,Option.bind_eq_some_iff] at hx ⊢
  obtain ⟨r,hr,hx⟩ := hx
  exact ⟨(List.getElem?_eq_some_iff.mp hr).1,r,prior (h t) hr,hx⟩

private theorem cmp {a b i p j d i' p' j' d' e e' : Nat}
    (ha : posN rs i p j d < N rs) (hb : posN rs i' p' j' d' < N rs)
    (ha' : posN us i p j e < N us) (hb' : posN us i' p' j' e' < N us)
    (hp : p < M rs) (hj : j < M rs) (hd : d < S rs)
    (hp' : p' < M rs) (hj' : j' < M rs) (hd' : d' < S rs)
    (hq : p < M us) (hf : j < M us) (he : e < S us)
    (hq' : p' < M us) (hf' : j' < M us) (he' : e' < S us)
    (cmpDigit : d < d' ↔ e < e') :
    1 + (a * N rs + posN rs i p j d) < 1 + (b * N rs + posN rs i' p' j' d') ↔
      1 + (a * N us + posN us i p j e) < 1 + (b * N us + posN us i' p' j' e') := by
  rw [Nat.add_lt_add_iff_left,Nat.add_lt_add_iff_left,mix_iff ha hb,mix_iff ha' hb',
    posN_lt_iff hp hj hd hp' hj' hd',posN_lt_iff hq hf he hq' hf' he',cmpDigit]

/-- No change in the order on old events. No restriction on the new
events' keys is needed for this direction. -/
theorem stable (prefixes : ∀ t, rs t <+: us t)
    (keys : ∀ t i p j, i < (rs t).length → k' t i p j = k t i p j)
    {a b : Name T L} (ha : Good rs a) (hb : Good rs b) :
    keyRank rs k σ a < keyRank rs k σ b ↔ keyRank us k' σ a < keyRank us k' σ b := by
  have hs : 0 < S rs := by unfold S; omega
  have ht : 0 < S us := by unfold S; omega
  have hr0 : 0 < M rs := by unfold M; omega
  have hu0 : 0 < M us := by unfold M; omega
  cases a <;> cases b
  case init.init => rfl
  all_goals try solve | simp only [keyRank]; omega
  case own.own t i p j t' i' p' j' =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨hi,hx'⟩ := prior_own prefixes hx
    obtain ⟨hi',hy'⟩ := prior_own prefixes hy
    simp only [keyRank_own,keys _ _ _ _ hi,keys _ _ _ _ hi']
    apply cmp (own_lt (ownAt_mem hx)) (own_lt (ownAt_mem hy))
      (own_lt (ownAt_mem hx')) (own_lt (ownAt_mem hy'))
      (bound (ownAt_mem hx)).1 (bound (ownAt_mem hx)).2 hs
      (bound (ownAt_mem hy)).1 (bound (ownAt_mem hy)).2 hs
      (bound (ownAt_mem hx')).1 (bound (ownAt_mem hx')).2 ht
      (bound (ownAt_mem hy')).1 (bound (ownAt_mem hy')).2 ht Iff.rfl
  case own.unit t i p j t' i' u' j' =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨hi,hx'⟩ := prior_own prefixes hx
    obtain ⟨hi',hy'⟩ := prior_unit prefixes hy
    simp only [keyRank_own,keyRank_unit hy,keyRank_unit hy',keys _ _ _ _ hi,keys _ _ _ _ hi']
    have ⟨_,hu,hj,hy0⟩ := unit_lt hy
    have ⟨_,hu',hj',hy1⟩ := unit_lt hy'
    exact cmp (own_lt (ownAt_mem hx)) hy0 (own_lt (ownAt_mem hx')) hy1
      (bound (ownAt_mem hx)).1 (bound (ownAt_mem hx)).2 hs hr0 hu (digit_lt hj)
      (bound (ownAt_mem hx')).1 (bound (ownAt_mem hx')).2 ht hu0 hu' (digit_lt hj') (by omega)
  case unit.own t i u j t' i' p' j' =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨hi,hx'⟩ := prior_unit prefixes hx
    obtain ⟨hi',hy'⟩ := prior_own prefixes hy
    simp only [keyRank_own,keyRank_unit hx,keyRank_unit hx',keys _ _ _ _ hi,keys _ _ _ _ hi']
    have ⟨_,hu,hj,hx0⟩ := unit_lt hx
    have ⟨_,hu',hj',hx1⟩ := unit_lt hx'
    exact cmp hx0 (own_lt (ownAt_mem hy)) hx1 (own_lt (ownAt_mem hy'))
      hr0 hu (digit_lt hj) (bound (ownAt_mem hy)).1 (bound (ownAt_mem hy)).2 hs
      hu0 hu' (digit_lt hj') (bound (ownAt_mem hy')).1 (bound (ownAt_mem hy')).2 ht (by omega)
  case unit.unit t i u j t' i' u' j' =>
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ha
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hb
    obtain ⟨hi,hx'⟩ := prior_unit prefixes hx
    obtain ⟨hi',hy'⟩ := prior_unit prefixes hy
    simp only [keyRank_unit hx,keyRank_unit hx',keyRank_unit hy,keyRank_unit hy',keys _ _ _ _ hi,keys _ _ _ _ hi']
    have ⟨_,hu,hj,hx0⟩ := unit_lt hx
    have ⟨_,hv,hk,hy0⟩ := unit_lt hy
    have ⟨_,hu',hj',hx1⟩ := unit_lt hx'
    have ⟨_,hv',hk',hy1⟩ := unit_lt hy'
    refine cmp hx0 hy0 hx1 hy1 hr0 hu (digit_lt hj) hr0 hv (digit_lt hk)
      hu0 hu' (digit_lt hj') hu0 hv' (digit_lt hk') ?_
    simp only [Nat.add_assoc,Nat.add_lt_add_iff_left,mix_iff hj hk,mix_iff hj' hk']

#print axioms stable

end Lachesis.Realizable
