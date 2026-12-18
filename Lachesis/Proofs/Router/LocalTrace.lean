import Proofs.Kit.Shape
import Proofs.Router.Local
import Proofs.Router.Trace

/-!
# Tracing the private array of eight winners

Each local store occupies one numbered write in the lane's trace. The
trace cannot skip those numbers, so all eight stores precede the
load in the selecting lane. No later write can touch a saved word.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  {u : Nat → Offers} {rs : List (StepOut Loc)} {p i k : Nat}

private theorem depot_byte {l : Loc} (h : l ∈ localWord t p) :
    ∃ b, l = .byte depot.name (some (t.1,some t.2)) b := by
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,rfl⟩

theorem localWord_disjoint {j : Nat} {l : Loc} (hp : l ∈ localWord t p) (hj : l ∈ localWord t j) :
    p = j := by
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
  obtain ⟨c,hc,he⟩ := List.mem_map.mp hj
  simp only [List.mem_range] at hb hc
  simp only [Loc.byte.injEq] at he
  omega

private theorem store_id {fp : List Loc} {n : Nat} (h : Store t u k fp n)
    (hl : ∃ l ∈ localWord t p, l ∈ fp) : k = 6 + p := by
  obtain ⟨l,hp,hl⟩ := hl
  cases h with
  | output _ h =>
    obtain ⟨_,_,hv⟩ := h.atByte l hl
    obtain ⟨_,_,_,_,he⟩ := KLaunch.allocLoc_heap hv
    obtain ⟨_,rfl⟩ := depot_byte hp
    cases he
  | shared h =>
    obtain ⟨_,rfl⟩ := depot_byte hp
    unfold sharedWord at hl
    split_ifs at hl <;> simp at hl
  | «local» => rw [localWord_disjoint hp hl]

private theorem store_word {fp : List Loc} {n : Nat} (h : Store t u k fp n)
    (hp : p < 8) (hk : k = 6+p) : fp = localWord t p ∧ n ≤ 287 := by
  cases h with
  | output h _ => cases h <;> omega
  | shared h => cases h <;> omega
  | @«local» j v _ hv =>
    rw [show j = p by omega]
    exact ⟨rfl,hv⟩

private theorem other_read {r : StepOut Loc} (h : Other t u rs i r) {st : List (Ev Loc)} {e : Ev Loc}
    (hs : st ∈ r.own) (he : e ∈ st) (hl : ∃ l ∈ localWord t p, l ∈ e.fp) :
    ∃ fp v, e = .acc ⟨fp,.read .weak .ret v⟩ := by
  obtain ⟨l,hp,hl⟩ := hl
  obtain ⟨b,rfl⟩ := depot_byte hp
  cases h with
  | load h =>
    obtain rfl := List.mem_singleton.mp hs
    obtain ⟨fp,v,h,_⟩ := h _ he
    exact ⟨fp,v,h⟩
  | _ =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    all_goals try casesm* (_ ∨ _)
    all_goals subst_vars
    all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    all_goals try casesm* (_ ∨ _)
    all_goals subst_vars
    all_goals simp [Ev.fp] at hl

private theorem write_before (ht : Trace t u rs i k) {j n : Nat} (hj : j < i)
    (h : rs[j]? = some ⟨[[.acc ⟨localWord t p,.write .weak n⟩]],[]⟩) :
    6 + p < k := by
  have hl : ∃ l ∈ localWord t p, l ∈ localWord t p := by
    have hm : Loc.byte depot.name (some (t.1,some t.2)) (4*p) ∈ localWord t p := by
      exact List.mem_map.mpr ⟨0,by simp,rfl⟩
    exact ⟨_,hm,hm⟩
  rcases ht.at_record hj h with ho|⟨m,hm,_,fp,v,hw,hr⟩
  · obtain ⟨_,_,he⟩ := other_read ho (List.mem_singleton_self _) (List.mem_singleton_self _) hl
    cases he
  cases hr
  exact store_id hw hl ▸ hm

variable {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

/-- At a load of one of the eight saved indices the same thread already
stored that word. In an admitted execution of records extending the lane's
(`hrs`), its load returns exactly the index it saved, whatever result within
PTX's error the approximate tanh gives. -/
theorem Trace.local_value (hd : decodeKernelText text = .ok d)
    (hL : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t))
    (he : (ℓ.prog d).ExecutesUpTo runs G) (ha : G.Admitted)
    {v : Val} {a : E} (hrs : rs <+: runs t) (ht : Trace t u rs i 14) (hp : p < 8)
    (hi : rs[i]? = some ⟨[[.acc ⟨localWord t p,.read .weak .ret v⟩]],[]⟩)
    (hae : G.ev a = .own t (t,i) 0 (.acc ⟨localWord t p,.read .weak .ret v⟩))
    (cover : ∀ j < i, ∀ x, ownAt runs t j 0 0 = some x → ∃ e, G.ev e = .own t (t,j) 0 x) :
    ∃ n ≤ 287, v = .num n ∧ Stored rs i (localWord t p) n := by
  obtain ⟨tl,htl⟩ := hrs
  have hlen := (List.getElem?_eq_some_iff.1 hi).1
  have hat {k} (hk : k ≤ i) : (runs t)[k]? = rs[k]? := by
    rw [← htl, List.getElem?_append_left (by omega)]
  obtain ⟨fp,n,hs,j,hj,hwrite⟩ := ht.stored (m := 6+p) (by omega) (by simp [Needed]; omega)
  obtain ⟨rfl,hn⟩ := store_word hs hp rfl
  obtain ⟨w,hw⟩ := cover j hj (.acc ⟨localWord t p,.write .weak n⟩) (by simp [ownAt,hat hj.le,hwrite])
  refine ⟨n,hn,?_,j,hj,hwrite⟩
  refine Lachesis.Router.local_value hd hL he ha hj (by omega) (by simp [localWord])
    (fun _ h => depot_byte h) hw hae ?_
  intro k a b e hjk hki hown hl
  rw [ownAt,hat hki] at hown
  rcases hjk.eq_or_lt with rfl | hjk
  · simp only [hwrite,Option.bind_some,StepOut.own_one] at hown
    exact .inr ⟨rfl,hown.1,hown.2.1⟩
  rcases hki.eq_or_lt with rfl | hki
  · simp only [hi,Option.bind_some,StepOut.own_one] at hown
    exact .inl ⟨_,_,hown.2.2⟩
  obtain ⟨r,hk,hx⟩ := Option.bind_eq_some_iff.mp hown
  rcases ht.at_record hki hk with ho|⟨m,_,ht',fp,v,hw,hr⟩
  · obtain ⟨st,ha,hb⟩ := Option.bind_eq_some_iff.mp hx
    exact .inl (other_read ho (List.mem_of_getElem? ha) (List.mem_of_getElem? hb) hl)
  subst r
  obtain ⟨_,_,rfl⟩ := (StepOut.own_one _ _ _ _).mp hx
  have hm := store_id hw hl
  have := write_before ht' hjk hwrite
  omega

#print axioms Trace.local_value

end Lachesis.Router
