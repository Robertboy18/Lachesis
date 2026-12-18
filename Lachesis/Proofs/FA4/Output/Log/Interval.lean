import Proofs.FA4.Output.Log.Visit

/-!
# The register assertion at this tile's tail

Replay the safety proof's checked intervals on the same tape. At a
boundary the preceding tiles are exactly those whose final sum read
has already occurred. A tail has to include that read, and the strict
order of its log precludes a second one.
-/

namespace Lachesis.FA4.Out.Log

open Lachesis.Front Lachesis.Flow
open Cut (Slice Page)
open Normalize (start)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i g dst a n : Nat} {addr : Src Reg} {s : Slice} {p : Path}
  {rows : List Cut.Row}

def Before (f : Profile ℓ runs) (u : Thread ℓ) (g : Nat) (s : Slice) (n : Nat) : Prop :=
  ∀ ⦃k a⦄, k < (runs u).length → f.pos u k = mark ℓ g a → (k < n ↔ a+1 < s.o)

private theorem advance (H : History d f G) (ht : Matrix.Correction c u)
    (hp : Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hg : g < 2) (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : s.Valid (passes ℓ u.1) (keys ℓ) u.2) (hb : Before f u g s n)
    (he : s.Expected (Cut.inspectAll (Cut.census d.body.toArray)) ℓ d
      (loadedBase x) u (f.wins u) p.log)
    (ho : p.log.Pairwise (fun x y => x.1 < y.1))
    (hx : x.Follows n (s.word ℓ (loadedBase x) u.1) p) :
    Before f u g (s.next (passes ℓ u.1) (keys ℓ) u.2) (n+p.log.length) := by
  have visit {j a} (hj : j < (runs u).length) (pos : f.pos u j = mark ℓ g a)
      (lo : n ≤ j) (hi : j < n+p.log.length) :
      ∃ r, p.log[j-n]? = some (start g,r) ∧
        Seen ((ℓ.prog d).env u) (x.st j) (r.map (Call.eval (s.word ℓ (loadedBase x) u.1))) := by
    have hr := List.getElem?_eq_getElem (show j-n < p.log.length by omega)
    generalize p.log[j-n] = z at hr
    obtain ⟨pc,r⟩ := z
    have hh := hx.atPC hr (by rw [Nat.add_sub_of_le lo]; exact x.live_of_lt hj)
    rw [Nat.add_sub_of_le lo] at hh
    have hpc : pc = start g := by rw [← hh.1,Softmax.location hp hj,pos]; rfl
    subst pc
    exact ⟨r,hr,hh.2⟩
  have hstep := s.step (passes ℓ u.1) (keys ℓ) u.2
  have hgroup := ht.group
  have multi : Cut.multi u.2 := by simp [Cut.multi]; omega
  intro j a hj pos
  constructor
  · intro hi
    rcases lt_or_ge j n with hjn|hjn
    · have := (hb hj pos).mp hjn; omega
    obtain ⟨r,hj',hseen⟩ := visit hj pos hjn hi
    obtain ⟨a',ha',rfl⟩ := identifies H hg hl hj (by rw [Softmax.location hp hj,pos]; rfl)
      hs he (List.mem_of_getElem? hj') hseen
    have le : a ≤ a' := by
      by_contra! lt
      obtain ⟨k,hk,hpk⟩ := reached H ht hg ha'
      have hkj : k < j := (f.lt hk hj).mp (by rw [hpk,pos]; exact .inl (by simp [mark,lt]))
      have hlk : n ≤ k := Nat.le_of_not_gt (fun h => (Nat.lt_irrefl _) ((hb hk hpk).mp h))
      obtain ⟨_,hk',-⟩ := visit hk hpk hlk (by omega)
      obtain ⟨hk₁,hk₂⟩ := List.getElem?_eq_some_iff.mp hk'
      obtain ⟨hj₁,hj₂⟩ := List.getElem?_eq_some_iff.mp hj'
      have hlt := List.pairwise_iff_getElem.mp ho _ _ hk₁ hj₁ (by omega)
      rw [hk₂,hj₂] at hlt
      exact (Nat.lt_irrefl _) hlt
    simpa [Slice.next] using le
  · intro ha
    by_contra! l
    have hna : s.o ≤ a+1 := by
      by_contra! h
      have := (hb hj pos).mpr h
      omega
    have hs' : s = ⟨a+1,keys ℓ⟩ := by
      cases s
      simp only [Slice.Valid,Slice.next,multi,Slice.mk.injEq,show u.2.val < 480 by omega,
        ↓reduceIte, true_and] at hs ha hna ⊢
      split_ifs at ha <;> simp only at ha <;> omega
    subst s
    have ha' : a < passes ℓ u.1 := (hs.2.2.2 (keys_range ℓ).1).2.1
    obtain ⟨r,hr⟩ := listed ht hg ha' he
    obtain ⟨k,hk,hpc⟩ := List.mem_iff_getElem.mp hr
    have hk' : n+k < (runs u).length := by omega
    have hread := (hx.atPC (List.getElem?_eq_some_iff.mpr ⟨hk,hpc⟩) (x.live_of_lt hk')).1
    obtain ⟨a',hp'⟩ := marked H hp hg hl hk' hread
    have hlt := f.mono hj (show n+k < j by omega)
    rw [hp',pos] at hlt
    change Point.Lt _ _ at hlt
    simp only [Point.Lt,mark,Nat.lt_irrefl,or_false,and_false] at hlt
    exact (not_lt_of_ge (Nat.le_add_right _ _)) ((hb hk' hp').mpr hlt)

private theorem locate (H : History d f G) (ht : Matrix.Correction c u)
    (hp : Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hg : g < 2) (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (target : Slice) (hvalid : target.Valid (passes ℓ u.1) (keys ℓ) u.2)
    {s : Slice} {n : Nat} (hs : s.Valid (passes ℓ u.1) (keys ℓ) u.2) (hzero : s.o = 0 → n = 0)
    (hr : s.Ready (f.wins u) x n) (hb : Before f u g s n) (hle : s ≤ target) :
    ∃ k, target.Ready (f.wins u) x k ∧ Before f u g target k := by
  by_cases h : s = target
  · subst s; exact ⟨n,hr,hb⟩
  obtain ⟨p,he,ho,-,hx,_,hend⟩ := Slice.interval (Cut.checked H.book.input.decode)
    H.book.input x hs hzero hr
  have hnext := hvalid.next_le hle h
  have hlo : s.o ≤ passes ℓ u.1 := by
    have := s.step (passes ℓ u.1) (keys ℓ) u.2
    have := hvalid.1
    change Slice.Le _ _ at hnext
    simp only [Slice.Valid,Slice.Le] at hvalid hnext
    omega
  have hs' := hs.next hlo
  have hn : (s.next (passes ℓ u.1) (keys ℓ) u.2).o ≠ 0 := by
    have hstep := s.step (passes ℓ u.1) (keys ℓ) u.2
    have := hs'.2.2.2
    omega
  rw [Slice.AtEnd,ite_eq_left hlo] at hend
  exact locate H ht hp hg hl target hvalid hs' (fun h => (hn h).elim) hend
    (advance H ht hp hg hl hs hb he ho hx) hnext
termination_by (passes ℓ u.1 + 1 - s.o,keys ℓ - s.j)
decreasing_by
  have hstep := s.step (passes ℓ u.1) (keys ℓ) u.2
  have := hs'.1
  have := hs'.2.1
  rcases hstep with h | ⟨h,h'⟩
  · apply Prod.Lex.left; omega
  · rw [h]
    apply Prod.Lex.right
    omega

theorem tail (H : History d f G) (ht : Matrix.Correction c u)
    (hp : Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hg : g < 2) (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hi : i < (runs u).length) (hpos : f.pos u i = mark ℓ g a) (ha : a < passes ℓ u.1) :
    ∃ n ≤ i, Slice.Ready (f.wins u) x ⟨a+1,keys ℓ⟩ n ∧
      ∀ j, n ≤ j → j ≤ i → (x.st j).pc = start g → j = i := by
  have hu := ht.group
  have ht' : Slice.Valid (passes ℓ u.1) (keys ℓ) u.2 ⟨a+1,keys ℓ⟩ :=
    ⟨by dsimp; omega,le_rfl,fun _ _ => by omega,fun _ => ⟨Nat.succ_pos _,ha,by simp [Cut.multi]; omega⟩⟩
  have zero : Before f u g Slice.first 0 := by intro j v _ _; simp [Slice.first]
  obtain ⟨n,hr,hb⟩ := locate H ht hp hg hl _ ht' (Slice.first_valid _ _ _) (fun _ => rfl)
    (Slice.ready_zero H.book.input.decode H.book.input.contract x _) zero (Slice.from_first _)
  have hle : n ≤ i := Nat.le_of_not_gt (fun h => (Nat.lt_irrefl _) ((hb hi hpos).mp h))
  refine ⟨n,hle,hr,?_⟩
  intro j lo hj hpc
  obtain ⟨a',hp'⟩ := marked H hp hg hl (lt_of_le_of_lt hj hi) hpc
  exact hj.eq_or_lt.resolve_right fun h => by
    have hlt := f.mono hi h
    rw [hp',hpos] at hlt
    change Point.Lt _ _ at hlt
    simp only [Point.Lt,mark,Nat.lt_irrefl,or_false,and_false] at hlt
    exact (not_lt_of_ge lo) ((hb (lt_trans h hi) hp').mpr hlt)

#print axioms tail

end Lachesis.FA4.Out.Log
