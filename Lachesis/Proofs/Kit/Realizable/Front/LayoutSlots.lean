import Proofs.Kit.Realizable.Front.LayoutDecl

/-!
# From variable declarations to slots

Every declared name gets the index of its text, starting from zero.
The type table and vector arity limit a variable's natural alignment.
-/

namespace Lachesis.Realizable.Layout

open Front

/-- Raising a 4- or 8-byte alignment to this vector's size preserves it. -/
def Natural (d : PTX.VarDecl) : Prop :=
  let w := d.ty.width / 8 * d.vec
  ∀ k, k = 4 ∨ k = 8 → k ≤ w → w % k = 0

def numbers (d : PTX.VarDecl) : List Nat := d.items.map (·.varId)

structure Numbered (texts : Array String) (ds : List PTX.VarDecl) : Prop where
  nums : ds.flatMap numbers = List.range texts.size
  natural : ∀ d ∈ ds, Natural d

private theorem width {s t v} (e : scalarOf s = .ok t) (hv : v ∈ [1,2,4])
    (k : Nat) (hk : k = 4 ∨ k = 8) : k ≤ t.width / 8 * v → t.width / 8 * v % k = 0 := by
  unfold scalarOf at e
  split at e <;> try cases e
  rename_i hx
  have hm : (s,t) ∈ PTX.types := lookup_mem hx
  have hh : PTX.types.all fun p => [1,2,4].all fun n => [4,8].all fun k =>
      decide (k ≤ p.2.width / 8 * n → p.2.width / 8 * n % k = 0) := by decide
  have h := List.all_eq_true.mp (List.all_eq_true.mp hh _ hm) _ hv
  exact of_decide_eq_true (List.all_eq_true.mp h k (by simpa using hk))

private theorem var {d v n} (h : Legal d) (e : varDeclOf d n = .ok v) :
    Natural v ∧ numbers v = (List.range d.items.length).map (n + ·) := by
  unfold varDeclOf at e
  obtain ⟨_,_,e⟩ := bind_ok.mp e
  obtain ⟨t,ht,e⟩ := bind_ok.mp e
  obtain rfl := pure_ok.mp e
  refine ⟨width ht h,List.ext_getElem (by simp [numbers]) ?_⟩
  intro i hi hj
  simp [numbers]

theorem numbered {ds texts decls} (h : ∀ d ∈ ds, Legal d)
    (e : varsOf ds = .ok (texts,decls)) : Numbered texts decls := by
  induction ds using List.reverseRecOn generalizing texts decls with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (#[],[]) = (texts,decls) from Except.ok.inj e)
    exact ⟨rfl,by simp⟩
  | append_singleton ds d ih =>
    unfold varsOf at e
    rw [List.foldlM_append] at e
    obtain ⟨⟨ss,vs⟩,hvs,e⟩ := bind_ok.mp e
    have hs := ih (fun _ hd => h _ (List.mem_append_left _ hd)) hvs
    simp only [List.foldlM_cons,List.foldlM_nil] at e
    obtain ⟨⟨ss',vs'⟩,ha,e⟩ := bind_ok.mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp e)
    obtain ⟨v,hv,ha⟩ := bind_ok.mp ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (pure_ok.mp ha)
    have hd := h d (by simp)
    have ⟨hn,hnum⟩ := var hd hv
    constructor
    · simp only [List.flatMap_append,List.flatMap_singleton,hs.nums,hnum,Nat.zero_add,
        Array.size_append,List.size_toArray,List.length_map,List.range_add]
    · intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact hs.natural d hd
      · obtain rfl := List.mem_singleton.mp hd; exact hn

/-! ## Shared names

The check for ambiguous shared names rules out a previous occurrence.
Such a text is unaltered by `apart`, and determines its variable number. -/

def Unique (xs : Array String) (i : Nat) := xs.toList.count (xs.getD i "") ≤ 1

variable {xs : Array String} {i j : Nat}

private theorem getD (h : i < xs.size) : xs.getD i "" = xs[i] := by
  simp [h]

private theorem fresh (h : i < xs.size) (hu : Unique xs i) :
    xs[i] ∉ xs.extract 0 i := by
  have hi : i < xs.toList.length := by simpa
  have hh := congrArg (List.count xs[i]) (List.take_append_drop i xs.toList)
  rw [List.drop_eq_getElem_cons hi,List.count_append,List.count_cons,Array.getElem_toList,
    beq_self_eq_true,ite_eq_left rfl] at hh
  unfold Unique at hu
  rw [getD h] at hu
  intro hm
  have hh' : xs[i] ∈ xs.toList.take i := by
    have hm' := Array.mem_toList_iff.mpr hm
    simpa [List.extract_eq_take_drop] using hm'
  have := List.count_pos_iff.mpr hh'
  omega

private theorem same (h : i < xs.size) (hu : Unique xs i) :
    (apart xs).getD i "" = xs[i] := by
  rw [getD (by simpa [apart] using h)]
  simp [apart,fresh h hu]

theorem apart_inj (hi : i < xs.size) (hj : j < xs.size) (h : Unique xs i) (g : Unique xs j)
    (he : (apart xs).getD i "" = (apart xs).getD j "") : i = j := by
  rw [same hi h,same hj g] at he
  rcases lt_trichotomy i j with ht|ht|ht
  · exact (fresh hj g (Array.mem_extract_iff_getElem.mpr ⟨i,by omega,by simpa using he⟩)).elim
  · exact ht
  · exact (fresh hi h (Array.mem_extract_iff_getElem.mpr ⟨j,by omega,by simpa using he.symm⟩)).elim

theorem named_unique {ds others items named}
    (e : namedOf xs ds others items = .ok named) {d : PTX.VarDecl}
    (hd : d ∈ ds) (hs : d.space = .shared) (hi : i ∈ numbers d) : Unique xs i := by
  dsimp only [namedOf] at e
  split at e
  · cases e
  rename_i ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
  have hh := List.find?_eq_none.mp (Option.eq_none_iff_forall_ne_some.mpr ht) _ (List.mem_flatMap.mpr
    ⟨d,List.mem_filter.mpr ⟨hd,by simp [hs]⟩,List.mem_map.mpr ⟨k,hk,rfl⟩⟩)
  simp only [decide_eq_true_eq,List.count_append] at hh
  unfold Unique
  omega

/-! ## Slot placement

`buildLayout` partitions the declarations by linkage, retaining their
numbers. Both loops append slots and may omit unused numbers. The
effective alignment accounts for a larger natural alignment or the
minimum for an external declaration. -/

private theorem reordered {α : Type} {ds : List α} {p q r : α → Bool}
    (partition : ∀ d, (q d && !p d) = q d ∧ (!q d && !p d) = r d) :
    (ds.filter p ++ ds.filter q ++ ds.filter r).Perm ds := by
  have h := List.filter_append_perm q (ds.filter fun d => !p d)
  rw [List.filter_filter,List.filter_filter,funext (fun d => (partition d).1),
    funext (fun d => (partition d).2)] at h
  rw [List.append_assoc]
  exact (h.append_left (ds.filter p)).trans (List.filter_append_perm p ds)

private theorem aligned {d : PTX.VarDecl} (hd : Natural d)
    {al : Nat} (ha : 0 < al) (off k : Nat) (hk : k = 4 ∨ k = 8) (he : al % k = 0) :
    PTX.alignUp off (max al (max (d.ty.width / 8 * d.vec)
      (if d.linkage == .extern then 16 else 1))) % k = 0 := by
  unfold PTX.alignUp
  apply Nat.mod_eq_zero_of_dvd
  apply dvd_mul_of_dvd_right
  apply Nat.dvd_of_mod_eq_zero
  have := hd k hk
  split <;> rcases hk with rfl | rfl <;> omega

structure SlotOK (xs : Array String) (q : PTX.VarSlot) : Prop where
  bound : q.varId < xs.size
  unique : q.space = .shared → Unique xs q.varId
  aligned : ∀ k, k = 4 ∨ k = 8 → q.align % k = 0 → q.offset % k = 0

private def Emits (xs : Array String) (ns : List Nat) (s t : Array PTX.VarSlot) :=
  ∃ us : List PTX.VarSlot, t.toList = s.toList ++ us ∧ (us.map (·.varId)).Sublist ns ∧
    ∀ q ∈ us, SlotOK xs q

private theorem emit {xs : Array String} {α β : Type} {ys : List α}
    {s t : β} {f : α → β → Except String (ForInStep β)}
    (get : β → Array PTX.VarSlot) (ids : α → List Nat)
    (e : forIn ys s f = .ok t)
    (step : ∀ y ∈ ys, ∀ z r, f y z = .ok r →
      ∃ z', r = .yield z' ∧ Emits xs (ids y) (get z) (get z')) :
    Emits xs (ys.flatMap ids) (get s) (get t) := by
  induction ys generalizing s with
  | nil =>
    rw [List.forIn_nil] at e
    obtain rfl := pure_ok.mp e
    exact ⟨[],by simp,by simp,by simp⟩
  | cons y ys ih =>
    rw [List.forIn_cons] at e
    obtain ⟨r,he,e⟩ := bind_ok.mp e
    obtain ⟨z,rfl,us,hu,hun,huq⟩ := step y List.mem_cons_self _ _ he
    obtain ⟨vs,hv,hvn,hvq⟩ := ih e (fun w hw => step w (List.mem_cons_of_mem _ hw))
    refine ⟨us ++ vs,by rw [hv,hu,List.append_assoc],?_,?_⟩
    · rw [List.map_append,List.flatMap_cons]
      exact hun.append hvn
    · exact fun q hq => (List.mem_append.mp hq).elim (huq q) (hvq q)

private theorem collect {xs ds ys b} (h : Numbered xs ds) (hr : List.Perm ys ds)
    (e : Emits xs (ys.flatMap numbers) #[] b) :
    (b.toList.map (·.varId)).Nodup ∧ ∀ q ∈ b, SlotOK xs q := by
  obtain ⟨us,hu,hs,hq⟩ := e
  simp only [List.nil_append] at hu
  have hn := (hr.flatMap_right numbers).nodup_iff.mpr (by rw [h.nums]; exact List.nodup_range)
  exact ⟨by rw [hu]; exact hn.sublist hs,fun q hm => hq q (hu ▸ Array.mem_toList_iff.mpr hm)⟩

private theorem select {xs : Array String} {d : PTX.VarDecl}
    (p : PTX.VarDeclItem → Bool) {s t}
    (h : Emits xs ((d.items.filter p).flatMap fun i => [i.varId]) s t) :
    Emits xs (numbers d) s t := by
  obtain ⟨us,hu,hs,hq⟩ := h
  refine ⟨us,hu,hs.trans ?_,hq⟩
  have hm := ((List.filter_sublist (p := p) (l := d.items)).map (·.varId))
  rwa [← List.flatMap_singleton' ((d.items.filter p).map (·.varId)),List.flatMap_map] at hm

private theorem push {xs : Array String} {s : Array PTX.VarSlot} {r : ForInStep (Nat × Array PTX.VarSlot)}
    {q : PTX.VarSlot} {n : Nat} (h : (pure (ForInStep.yield (n,s.push q)) : Except String _) = .ok r)
    (hb : SlotOK xs q) : ∃ z, r = .yield z ∧ Emits xs [q.varId] s z.2 := by
  obtain rfl := pure_ok.mp h
  exact ⟨_,rfl,[q],by simp,.refl _,by simpa using hb⟩

set_option maxHeartbeats 800000 in
theorem slots {xs : Array String} {ds others items named j l}
    (h : Numbered xs ds) (hn : namedOf xs ds others items = .ok named)
    (e : PTX.buildLayout (ds.drop j ++ ds.take j) named = .ok l) :
    (l.slots.toList.map (·.varId)).Nodup ∧ ∀ q ∈ l.slots, SlotOK xs q := by
  unfold PTX.buildLayout at e
  extract_lets -underBinder +onlyGivenNames link ys at e
  have hr : ys.Perm ds := by
    refine List.Perm.trans (l₂ := ds.drop j ++ ds.take j) ?_
      (List.perm_append_comm.trans (by rw [List.take_append_drop]))
    unfold ys link
    apply reordered
    intro d
    cases d.linkage <;> exact ⟨rfl,rfl⟩
  have e := skip_if e (fun z => by cases z)
  obtain ⟨⟨a,b⟩,he,e⟩ := bind_ok.mp e
  obtain rfl := pure_ok.mp e
  clear e
  refine collect h hr ?_
  apply emit Prod.snd numbers he
  clear he
  intro d hd s r e
  have hd := hr.mem_iff.mp hd
  have e := skip_if e (fun z => by cases z)
  rcases ite_eq_iff.mp e with ⟨_,bad⟩ | ⟨hal,e⟩
  · cases bad
  simp only [Bool.or_eq_true,beq_iff_eq] at hal
  have ha : 0 < d.align.getD (d.ty.width / 8 * d.vec) := Nat.pos_of_ne_zero (fun h => hal (.inl h))
  obtain ⟨y,hy,e⟩ := bind_ok.mp e
  obtain rfl := pure_ok.mp e
  refine ⟨y,rfl,?_⟩
  apply select (fun i => d.space != .shared || named.contains i.varId)
  apply emit Prod.snd (fun i => [i.varId]) hy
  clear hy
  intro q hq s r e
  have hm : q.varId ∈ numbers d := List.mem_map.mpr ⟨q,(List.mem_filter.mp hq).1,rfl⟩
  have hb : q.varId < xs.size := List.mem_range.mp
    (h.nums ▸ List.mem_flatMap.mpr ⟨d,hd,hm⟩)
  have hu : d.space = .shared → Unique xs q.varId := fun hs => named_unique hn hd hs hm
  have e := skip_if e (fun z => by cases z)
  dsimp only at e
  split at e
  all_goals
    have e := skip_if e (fun z => by cases z)
    have e := skip_if e (fun z => by cases z)
    refine push e ⟨hb,hu,?_⟩
  · exact aligned (h.natural _ hd) ha s.1
  · exact fun k _ _ => Nat.zero_mod k

end Lachesis.Realizable.Layout
