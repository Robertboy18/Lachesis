import Proofs.Router.Classify

/-!
# The stores seen by shared and local reads

The relevant publisher need not be the reading lane. A returned CTA wait
provides a matching arrival from every lane. For a group score, one such
arrival first bounds the election result, then the arrival of the lane it
names provides the actual store. The barrier orders that store before
the read. For a local index the trace gives program order directly.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i p n : Nat} {fp : List Loc} {v : Val}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {e : E}

/-- The execution contains the store named by a trace's prefix. -/
theorem Stored.event (he : (ℓ.prog d).Executes runs G) (h : Stored (runs t) i fp n) :
    ∃ a j, j < i ∧ G.ev a = .own t (t,j) 0 (.acc ⟨fp,.write .weak n⟩) := by
  obtain ⟨j,hj,hr⟩ := h
  obtain ⟨a,ha⟩ := he.own_of (k := 0) (j := 0) (x := .acc ⟨fp,.write .weak n⟩) hr rfl
  exact ⟨a,j,hj,ha⟩

theorem local_source (he : (ℓ.prog d).Executes runs G)
    (hp : Stored (runs t) i (localWord t p) n)
    (hy : G.ev e = .own t (t,i) 0 (.acc ⟨localWord t p,.read .weak .ret v⟩)) :
    ∃ x j, G.ev x = .own t (t,j) 0 (.acc ⟨localWord t p,.write .weak n⟩) ∧ G.Cause x e := by
  obtain ⟨x,j,hj,hx⟩ := hp.event he
  obtain ⟨_,_,_,_,hro,-⟩ := he
  exact ⟨x,j,hx,cause_of_po hro hx hy (.inl hj)⟩

/-- All 520 words have a publisher, even when an indirect read crosses
the boundary of one of the arrays. -/
private theorem publisher (hc : Launch ℓ d) (c : Fin ℓ.nctas) (hp : p < 520)
    (h : ∀ w, w < 8 → leader (wire (ℓ := ℓ) runs c w) < 32) :
    ∃ u k, u.1 = c ∧ Publishes u (wire (ℓ := ℓ) runs c (u.2.val/32)) k p := by
  have := hc.nthreads
  by_cases hs : p < 256
  · exact ⟨(c,⟨p,by omega⟩),3,rfl,.score⟩
  by_cases hb : p < 512
  · let u : Fin ℓ.nctas × Fin ℓ.nthreads := (c,⟨p-256,by omega⟩)
    refine ⟨u,4,rfl,?_⟩
    have heq : p = 256 + u.2.val := by dsimp [u]; omega
    rw [heq]
    exact .bias
  let w := p - 512
  let q := leader (wire (ℓ := ℓ) runs c w)
  have hw : w < 8 := by unfold w; omega
  have hq : q < 32 := h w hw
  let u : Fin ℓ.nctas × Fin ℓ.nthreads := (c,⟨32*w+q,by omega⟩)
  have hu : u.2.val / 32 = w := by dsimp [u]; omega
  have heq : p = 512 + u.2.val / 32 := by rw [hu]; unfold w; omega
  refine ⟨u,5,rfl,?_⟩
  rw [heq]
  apply Publishes.group
  rw [hu]
  change q = (32*w+q) % 32
  omega

/-- A shared read has a causally prior store of that same word in its CTA. -/
theorem shared_source (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hp : p < 520) (hpass : Passed t (runs t) i)
    (hy : G.ev e = .own t (t,i) 0 (.acc ⟨sharedWord t.1 p,.read .weak .ret v⟩)) :
    ∃ x u j n, u.1 = t.1 ∧
      G.ev x = .own u (u,j) 0 (.acc ⟨sharedWord t.1 p,.write .weak n⟩) ∧ G.Cause x e := by
  obtain ⟨i',hi',r,hr',phase,w,hw'⟩ := hpass
  have ho : ownAt runs t i' 3 0 =
      some (.acc ⟨[.bar t.1 0],.read (.strong .acquire .cta) (.wait (.past phase)) w⟩) := by
    simp [ownAt,hr',hw']
  obtain ⟨b,hb⟩ := he.own_event ho
  have hwait : G.WaitsOn (.bar t.1 0) phase t b := ⟨_,_,_,hb⟩
  have hw := bar_word (checked_barrier hd) hc.block hr he t.1
  have pub (u : Fin ℓ.nctas × Fin ℓ.nthreads) (hu : u.1 = t.1) :
      ∃ a j k z, G.ev a = .own u (u,j) k (.acc ⟨[.bar t.1 0],
        .rmw (.strong (.relaxed,.release) .cta) (.bar (0, none) 0 256 1) none z⟩) ∧
        Published u (wire (ℓ := ℓ) runs t.1 (u.2.val/32)) (runs u) j := by
    obtain ⟨_,_,_,_,_,hcta,-⟩ := id he
    have hct : G.cta u = t.1 := by rw [hcta]; exact congrArg Fin.val hu
    obtain ⟨a,⟨_,k,z,hev⟩,_⟩ := hw.arrived ha hwait u hct
    obtain ⟨j,_,_,rfl,hj,hm⟩ := he.upTo.own_at hev
    obtain ⟨_,ht⟩ := ht u
    exact ⟨a,j,k,z,hev,by rw [← hu]; exact ht.published (he.upTo.own_lt hev) hj hm⟩
  have leaders (w : Nat) (h : w < 8) : leader (wire (ℓ := ℓ) runs t.1 w) < 32 := by
    have := hc.nthreads
    obtain ⟨_,_,_,_,-,-,hl⟩ := pub (t.1,⟨32*w,by omega⟩) rfl
    simpa using hl
  obtain ⟨u,k,hu,hstore⟩ := publisher hc t.1 hp leaders
  obtain ⟨a,j,_,_,hev,hs,-⟩ := pub u hu
  obtain ⟨n,hn⟩ := hs k p hstore
  rw [hu] at hn
  obtain ⟨x,l,hl,hx⟩ := hn.event he
  have harr : G.Arrives (.bar t.1 0) 0 256 1 u a := ⟨_,_,_,hev⟩
  exact ⟨x,u,l,n,hu,hx,hw.publish ha harr hwait (Nat.zero_le _)
    (he.access_order hx hev (.inl hl)) (he.access_order hb hy (.inl hi'))
    (by simp [Exec.proxy,hx]) (by simp [Exec.proxy,hy])⟩

#print axioms local_source
#print axioms shared_source

end Lachesis.Router
