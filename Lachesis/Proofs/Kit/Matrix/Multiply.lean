import Proofs.Kit.Step

/-!
# Existence and access positions of a single-CTA multiply

Every measured path gives legal output words on every choice of inputs, with or without accumulation. A multiply writing at least one cell issues exactly one unit, with its reads indexed as in `Env.mmaReads` and one write at the next position.
-/

namespace Lachesis

variable {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}
  {k : MmaKind} {d a b i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)}
  {x : Mma} {rd : List (List L × AsyncOperand)} {ds : List L}

theorem Mma.word_of_out {arch : Nat} {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
    (hf : x.arith arch = some f) {vs : List Val} {v : Nat} (h : some v ∈ x.outs f vs) : v < 2 ^ 32 := by
  cases hacc : x.accumulate with
  | false => exact outs_lt hf hacc h
  | true =>
    unfold Mma.outs at h
    simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, -, _, -, h⟩ := h
    simp only [hacc, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, -, _, -, _, -, _, -, vc, -, c, hc, h⟩ := h
    apply arith_lt hf _ h
    cases vc <;> simp only [Val.part, Option.some.injEq, reduceCtorEq] at hc
    subst c
    exact Nat.mod_lt _ (by decide)

theorem mma_progress (hp : env.pair = none) (hx : env.mmaOf s k d o a aT b i ms en = some x)
    (hok : x.ok = true) (har : (x.arith env.arch).isSome)
    (hrd : env.mmaReads x = some rd) (hds : env.mmaCells x = some ds)
    {vs : List Val} (hv : vs.length = rd.length) :
    ∃ ws r, Instr.step env s (.mma k d o a aT b i ms en) [(vs,ws)] = some (r,s.adv) := by
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp har
  let ws := (x.outs f vs).map (·.getD 0)
  have h : ∀ p ∈ (x.outs f vs).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2) := by
    rintro ⟨u,w⟩ hw
    have he := mem_zip_map hw
    have hm := (List.of_mem_zip hw).1
    subst w
    cases u with
    | none => exact ⟨by decide, rfl⟩
    | some v => exact ⟨Mma.word_of_out hf hm, by simp⟩
  exact ⟨ws, _, mmaStep_some hp hx hok hf hrd hds hv (List.length_map _) h⟩

/-- The observable positions of the reads and write of a multiply with a nonempty destination. -/
def Mma.Record (x : Mma) (rd : List (List L × AsyncOperand)) (ds : List L) (r : StepOut L) : Prop :=
  r.own = [[.issue (.mma x.d (x.m,x.n) (if x.aTmem then some x.a else none))]] ∧
  ∃ u : List (Access L Nat .unit), r.unit = [u] ∧ u.length = rd.length+1 ∧
    (∀ (j : Nat) (fp : List L) (op : AsyncOperand), rd[j]? = some (fp,op) → ∃ v : Val, u[j]? = some ⟨fp,.read .weak (.feed op) v⟩) ∧
    ∃ w : Nat, u[rd.length]? = some ⟨ds,.write .weak w⟩

theorem mma_record {cs : List (List Val × List Nat)} (hp : env.pair = none)
    (hx : env.mmaOf s k d o a aT b i ms en = some x)
    (hrd : env.mmaReads x = some rd) (hds : env.mmaCells x = some ds) (hne : ds ≠ [])
    (hs : Instr.step env s (.mma k d o a aT b i ms en) cs = some (r,s')) :
    s' = s.adv ∧ x.Record rd ds r := by
  obtain ⟨-, vs, ws, -, _, -, _, hr, _, hd, hv, -, -, rfl, rfl⟩ := mmaStep_cases hp hx hs
  rw [hrd] at hr
  rw [hds] at hd
  cases hr; cases hd
  have hs : ds.isEmpty = false := by cases ds <;> simp_all only [ne_eq, not_true_eq_false, List.isEmpty_cons]
  rw [hs, ite_eq_right (by decide : ¬ false = true)]
  refine ⟨rfl, rfl, _, rfl, by simp [hv], ?_, ?_⟩
  · intro j fp op hj
    have hj' : j < rd.length := (List.getElem?_eq_some_iff.mp hj).choose
    have hjv : j < vs.length := hv.symm ▸ hj'
    rw [List.getElem?_append_left (by simpa [hv] using hj'), List.getElem?_map]
    rw [show (rd.zip vs)[j]? = some ((fp,op), vs[j]) from
      List.getElem?_zip_eq_some.mpr ⟨hj, List.getElem?_eq_getElem hjv⟩]
    exact ⟨_, rfl⟩
  · rw [List.getElem?_append_right (by simp [hv])]
    simp [hv]

theorem Mma.Record.at_unit {u : List (Access L Nat .unit)} {j : Nat} {z : Access L Nat .unit}
    (h : x.Record rd ds r) {q : Nat} (hu : r.unit[q]? = some u) (hz : u[j]? = some z) :
    q = 0 ∧ ((∃ fp op v, rd[j]? = some (fp,op) ∧ z = ⟨fp, .read .weak (.feed op) v⟩) ∨
      (j = rd.length ∧ ∃ w, z = ⟨ds,.write .weak w⟩)) := by
  obtain ⟨_, u', hr, hlen, hread, w, hw⟩ := h
  rw [hr] at hu
  cases q with
  | succ q => simp at hu
  | zero =>
    have he : u' = u := Option.some.inj hu
    subst u'
    refine ⟨rfl, ?_⟩
    by_cases hj : j < rd.length
    · obtain ⟨fp,op⟩ := rd[j]
      have hfp := List.getElem?_eq_getElem hj
      obtain ⟨v, e⟩ := hread _ _ _ hfp
      exact .inl ⟨_,_,v,hfp, Option.some.inj (hz.symm.trans e)⟩
    · have : j < u.length := (List.getElem?_eq_some_iff.mp hz).choose
      have hj' : j = rd.length := by omega
      subst j
      exact .inr ⟨rfl, w, Option.some.inj (hz.symm.trans hw)⟩

end Lachesis
