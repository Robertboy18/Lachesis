import Proofs.Router.Classify
import Proofs.Kit.Lines

/-!
# Each byte has at most one router store

A count address determines the grid-stride iteration and the global
thread number. Output addresses determine the row, column and, in the
packed tensor, the halfword. In shared memory, stores to group scores
come from the lane chosen in that warp's election. The trace excludes
a second execution of the same numbered store by one thread.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded} {t u : Fin ℓ.nctas × Fin ℓ.nthreads}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {a b : E} {l : Loc} {fp fp' : List Loc} {v v' i j k k' p p' : Nat}
  {x y : Tensor} {o o' s s' : Nat}

/-- The launch separates each output from every other tensor. -/
theorem InBuffer.same (hc : Launch ℓ d) (h : InBuffer ℓ x o s fp)
    (h' : InBuffer ℓ y o' s' fp') (hx : x.input = false) (hl : l ∈ fp) (hl' : l ∈ fp') :
    x = y ∧ ∃ i < s, ∃ j < s', o + i = o' + j := by
  obtain ⟨i,hi,ha⟩ := h.atByte l hl
  obtain ⟨j,hj,hb⟩ := h'.atByte l hl'
  have he := KLaunch.allocLoc_inj ha hb
  have hxy : x = y := by
    by_contra hne
    have := h.bound
    have := h'.bound
    rcases hc.apart x y hx hne h.present h'.present with hd | hd <;> omega
  subst y
  exact ⟨rfl,i,hi,j,hj,by omega⟩

theorem Output.not_input (h : Output t x o s k) : x.input = false := by cases h <;> rfl

private theorem Column.lt (h : Column t s i) : i < 8 + fused ℓ := by cases h <;> omega

private theorem Column.unique (h : Column t s i) (h' : Column u s' j) (he : i = j) :
    t.2 = u.2 ∧ s = s' := by
  cases h <;> cases h' <;> omega

private theorem Output.unique (hc : Launch ℓ d) (h : Output t x o s k) (h' : Output u x o' s' k')
    (hi : i < s) (hj : j < s') (he : o + i = o' + j) : t = u ∧ k = k' := by
  cases h <;> cases h'
  case count.count =>
    have ht : 256 * t.1.val + t.2.val < 256 * ℓ.grid.1 := by
      have := t.1.isLt
      have := t.2.isLt
      have := hc.nthreads
      have := hc.nctas
      omega
    have hu : 256 * u.1.val + u.2.val < 256 * ℓ.grid.1 := by
      have := u.1.isLt
      have := u.2.isLt
      have := hc.nthreads
      have := hc.nctas
      omega
    obtain ⟨hab,htid⟩ := divmod_eq (a := k) (b := k') ht hu (by omega)
    have := hc.nthreads
    have := t.2.isLt
    have := u.2.isLt
    exact ⟨Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),hab⟩
  case packed.packed _ _ c _ _ _ _ c' _ _ =>
    obtain ⟨ht,hn⟩ := divmod_eq (a := t.1.val) (b := u.1.val) c.lt c'.lt (by omega)
    obtain ⟨hu,hs⟩ := c.unique c' hn
    exact ⟨Prod.ext (Fin.ext ht) hu,by omega⟩
  case weight.weight _ _ c _ _ c' =>
    obtain ⟨ht,hn⟩ := divmod_eq (a := t.1.val) (b := u.1.val) c.lt c'.lt (by omega)
    obtain ⟨hu,hs⟩ := c.unique c' hn
    exact ⟨Prod.ext (Fin.ext ht) hu,by omega⟩
  case replay.replay =>
    exact ⟨Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),rfl⟩

set_option maxRecDepth 4096 in
private theorem sharedWord_unique {c c'} (hl : l ∈ sharedWord c p) (hl' : l ∈ sharedWord c' p') :
    c = c' ∧ p = p' := by
  have hsb : sigmoid.name ≠ biased.name := by decide +kernel
  have hsg : sigmoid.name ≠ groups.name := by decide +kernel
  have hbg : biased.name ≠ groups.name := by decide +kernel
  unfold sharedWord at hl hl'
  split_ifs at hl hl' <;>
    obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hl <;>
    obtain ⟨j,hj,h⟩ := List.mem_map.1 hl' <;>
    simp only [List.mem_range,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at h hi hj <;>
    simp only [hsb,hsg,hbg,hsb.symm,hsg.symm,hbg.symm,false_and,true_and] at h <;> omega

private theorem localWord_unique (hl : l ∈ localWord t p) (hl' : l ∈ localWord u p') :
    t = u ∧ p = p' := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.1 hl
  obtain ⟨j,hj,h⟩ := List.mem_map.1 hl'
  simp only [List.mem_range,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at h hi hj
  exact ⟨Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),by omega⟩

private theorem Publishes.unique (hc : Launch ℓ d)
    (h : Publishes t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) k p)
    (h' : Publishes u (wire (ℓ := ℓ) runs u.1 (u.2.val/32)) k' p')
    (hc' : t.1.val = u.1.val) (he : p = p') : t = u ∧ k = k' := by
  have := hc.nthreads
  have := t.2.isLt
  have := u.2.isLt
  cases h <;> cases h' <;> try omega
  all_goals try exact ⟨Prod.ext (Fin.ext hc') (Fin.ext (by omega)),rfl⟩
  rename_i ht hu
  have hw : t.2.val / 32 = u.2.val / 32 := by omega
  rw [hc',hw] at ht
  exact ⟨Prod.ext (Fin.ext hc') (Fin.ext (by omega)),rfl⟩

/-- A common byte forces both the thread and the write number. -/
theorem Store.unique (hc : Launch ℓ d)
    (h : Store t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) k fp v)
    (h' : Store u (wire (ℓ := ℓ) runs u.1 (u.2.val/32)) k' fp' v')
    (hl : l ∈ fp) (hl' : l ∈ fp') : t = u ∧ k = k' := by
  cases h with
  | output ho hp =>
    cases h' with
    | output ho' hp' =>
      obtain ⟨rfl,_,hi,_,hj,he⟩ := hp.same hc hp' ho.not_input hl hl'
      exact ho.unique hc ho' hi hj he
    | shared =>
      obtain ⟨_,_,rfl⟩ := hp.heap hl
      obtain ⟨_,_,h⟩ := sharedWord_byte hl'
      cases h
    | «local» =>
      obtain ⟨_,_,rfl⟩ := hp.heap hl
      obtain ⟨_,h⟩ := localWord_byte hl'
      cases h
  | shared h =>
    cases h' with
    | output _ hp =>
      obtain ⟨_,_,rfl⟩ := hp.heap hl'
      obtain ⟨_,_,h⟩ := sharedWord_byte hl
      cases h
    | shared h' =>
      obtain ⟨hc',he⟩ := sharedWord_unique hl hl'
      exact h.unique hc h' hc' he
    | «local» =>
      obtain ⟨_,_,rfl⟩ := sharedWord_byte hl
      obtain ⟨_,h⟩ := localWord_byte hl'
      simp at h
  | «local» =>
    cases h' with
    | output _ hp =>
      obtain ⟨_,_,rfl⟩ := hp.heap hl'
      obtain ⟨_,h⟩ := localWord_byte hl
      cases h
    | shared =>
      obtain ⟨_,_,rfl⟩ := sharedWord_byte hl'
      obtain ⟨_,h⟩ := localWord_byte hl
      simp at h
    | «local» =>
      obtain ⟨rfl,rfl⟩ := localWord_unique hl hl'
      exact ⟨rfl,rfl⟩

theorem Payload.store (h : Payload runs G a) (hw : G.Writes a) :
    ∃ t i fp n, G.ev a = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩) ∧
      (runs t)[i]? = some ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩ := by
  refine h.resolve_left ?_
  rintro ⟨_,_,_,_,hev,-⟩
  simp [Exec.Writes,Exec.acc?,hev,Op.writes] at hw

theorem Payload.load (h : Payload runs G a) (hr : G.Reads a) :
    ∃ t i fp v, G.ev a = .own t (t,i) 0 (.acc ⟨fp,.read .weak .ret v⟩) ∧ Input t (runs t) i fp := by
  refine h.resolve_right ?_
  rintro ⟨_,_,_,_,hev,-⟩
  simp [Exec.Reads,Exec.acc?,hev,Op.reads] at hr

theorem Payload.data (h : Payload runs G a) : G.Data a := by
  rcases h with ⟨_,_,_,_,hev,-⟩ | ⟨_,_,_,_,hev,-⟩
  · exact .read hev
  · exact .write hev

theorem Payload.num (h : Payload runs G a) (hw : G.Writes a) : ∃ n, G.wv a = .num n := by
  obtain ⟨_,_,_,n,hev,-⟩ := h.store hw
  exact ⟨n,by simp [Exec.wv,Exec.acc?,hev]⟩

/-- A lane cannot write the same byte in two distinct records. -/
private theorem write_index (hc : Launch ℓ d)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hi : (runs t)[i]? = some ⟨[[.acc ⟨fp,.write .weak v⟩]],[]⟩)
    (hj : (runs t)[j]? = some ⟨[[.acc ⟨fp',.write .weak v'⟩]],[]⟩)
    (hl : l ∈ fp) (hl' : l ∈ fp') : ¬i < j := by
  intro hij
  obtain ⟨_,ht⟩ := ht t
  obtain ⟨_,_,prev,hs⟩ := ht.store (List.getElem?_eq_some_iff.1 hj).choose hj
  obtain ⟨_,hm,_,hs'⟩ := prev.store hij hi
  exact hm.ne (hs'.unique hc hs hl hl').2

/-- A value identified by a store record is unique across the entire
launch, even when the two records name different candidate writers. -/
theorem Stored.unique (hc : Launch ℓ d)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (hn : fp ≠ []) (ha : Stored (runs t) k fp v) (hb : Stored (runs u) k' fp v') :
    v = v' := by
  obtain ⟨i,_,hi⟩ := ha
  obtain ⟨j,_,hj⟩ := hb
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨_,_,_,hs⟩ := (ht t).choose_spec.store (List.getElem?_eq_some_iff.mp hi).1 hi
  obtain ⟨_,_,_,hs'⟩ := (ht u).choose_spec.store (List.getElem?_eq_some_iff.mp hj).1 hj
  obtain ⟨rfl,_⟩ := hs.unique hc hs' hl hl
  obtain rfl : i = j := Nat.le_antisymm (Nat.le_of_not_gt (write_index hc ht hj hi hl hl))
    (Nat.le_of_not_gt (write_index hc ht hi hj hl hl))
  rw [hi] at hj
  cases hj
  rfl

/-- Two non-initial writes of any ordinary byte are the same event. -/
theorem Payload.unique (hc : Launch ℓ d) (he : (ℓ.prog d).Executes runs G)
    (ht : ∀ t, ∃ k, Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (runs t) (runs t).length k)
    (ha : Payload runs G a) (hb : Payload runs G b) (hw : G.Writes a) (hw' : G.Writes b)
    (hl : G.In a l) (hl' : G.In b l) : a = b := by
  obtain ⟨t,i,fp,n,hx,hi⟩ := ha.store hw
  obtain ⟨u,j,fp',n',hy,hj⟩ := hb.store hw'
  have h : l ∈ fp := by simpa [Exec.In,Exec.fp,hx,Ev.fp] using hl
  have h' : l ∈ fp' := by simpa [Exec.In,Exec.fp,hy,Ev.fp] using hl'
  obtain ⟨_,_,_,hs⟩ := (ht t).choose_spec.store (he.upTo.own_lt hx) hi
  obtain ⟨_,_,_,hs'⟩ := (ht u).choose_spec.store (he.upTo.own_lt hy) hj
  obtain ⟨rfl,_⟩ := hs.unique hc hs' h h'
  obtain rfl : i = j := Nat.le_antisymm (Nat.le_of_not_gt (write_index hc ht hj hi h' h))
    (Nat.le_of_not_gt (write_index hc ht hi hj h h'))
  obtain ⟨name,hinj,_,hn,-⟩ := he
  have pos {e fp n} (hev : G.ev e = .own t (t,i) 0 (.acc ⟨fp,.write .weak n⟩))
      (hr : (runs t)[i]? = some ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩) : name e = .own t i 0 0 := by
    obtain ⟨m,j,heq,hname,ho⟩ := Prog.own_name hn hev
    obtain rfl : i = m := (Prod.mk.inj heq).2
    cases j <;> simp [ownAt,hr] at ho
    exact hname
  exact hinj ((pos hx hi).trans (pos hy hj).symm)

#print axioms Store.unique
#print axioms Payload.unique

end Lachesis.Router
