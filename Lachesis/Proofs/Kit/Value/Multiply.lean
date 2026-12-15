import Proofs.Kit.Step

/-! # Single-CTA multiply values through the record

A row of the left operand and a column of the right one supply their elements in increasing significance. Each element can therefore be established at its own bit offset in the actual read. The accumulator and the result are indexed by the written rows, skipping any masked rows. Where the measured arithmetic fixes a result, the instruction's guard fixes that cell of the packed destination write.
-/

namespace Lachesis

/-- A run of `K` adjacent `w`-bit slices is the vector cut from their enclosing slice. -/
theorem Val.parts {v : Val} {w K r : Nat} {a : Nat → Nat} (hK : 0 < K)
    (h : ∀ k < K, v.part w (K*r+k) = some (a k)) :
    ∃ y, v.part (K*w) r = some y ∧
      (⟨(List.range K).map fun k => bits y (w*k) w,Numerics.operand_length⟩ :
        { xs : List Nat // xs.length = K }) = ⟨(List.range K).map a,Numerics.operand_length⟩ := by
  have hv := h 0 hK
  cases v <;> try contradiction
  rename_i n
  refine ⟨_,rfl,Subtype.ext ?_⟩
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hw : w*k+w ≤ K*w := by
    rw [← Nat.mul_succ,Nat.mul_comm K w]
    exact Nat.mul_le_mul_left w hk
  have he := h k hk
  simp only [Val.part,bits,Option.some.injEq] at he ⊢
  rw [bits_mod _ _ _ _ hw,Nat.div_div_eq_div_mul,← pow_add,
    show K*w*r+w*k = w*(K*r+k) by ring]
  exact he

/-- Read one packed element from an enclosing word. A store may already
have discarded high bits beyond that word. -/
theorem Val.subpart {v : Val} {a w r y j : Nat} (hj : j < a)
    (h : v.part (a*w) r = some (y % 2^(a*w))) :
    v.part w (a*r+j) = some (y / 2^(w*j) % 2^w) := by
  have he : w*j+w ≤ a*w := by
    rw [← Nat.mul_succ,Nat.mul_comm a w]
    exact Nat.mul_le_mul_left w hj
  cases v <;> try contradiction
  simp only [Val.part,bits,Option.some.injEq] at h ⊢
  rw [← bits_mod y _ _ _ he,← h,bits_mod _ _ _ _ he,Nat.div_div_eq_div_mul,← pow_add,
    show a*w*r+w*j = w*(a*r+j) by ring]

#print axioms Val.subpart

namespace Mma

variable {x : Mma} {f : (a b : { xs : List Nat // xs.length = x.kind.k }) → Nat → Option Nat}
  {row col c n : Nat} {A B : Val} {a b : Nat → Nat}

/-- The result at column `col` of the `i`th written row, with and without accumulation. -/
theorem outs_cell {vs : List Val} {i : Nat} (hrow : (x.rows)[i]? = some row) (hc : col < x.n)
    (hA : vs[0]? = some A) (hB : vs[1]? = some B)
    (ha : ∀ k < x.kind.k, A.part (8*x.kind.bytes) (x.kind.k*row+k) = some (a k))
    (hb : ∀ k < x.kind.k, B.part (8*x.kind.bytes) (x.kind.k*col+k) = some (b k))
    (hC : (if x.accumulate then (vs[2]?).bind (·.part 32 (x.n*i+col)) else some 0) = some c) :
    (x.outs f vs)[x.n*i+col]? = some (f ⟨(List.range x.kind.k).map a,Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map b,Numerics.operand_length⟩ c) := by
  have hk : 0 < x.kind.k := by cases x.kind <;> decide
  obtain ⟨_,hp,hpa⟩ := Val.parts hk ha
  obtain ⟨_,hq,hpb⟩ := Val.parts hk hb
  unfold outs
  simp only [List.flatMap_def]
  rw [flatten_getElem? (n := x.n) (fun z hz => by obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hz; simp) hc]
  simp only [List.getElem?_map,List.getElem?_zipIdx,hrow,List.getElem?_range hc,
    Option.map_some,Option.bind_some,Option.bind_eq_bind,Nat.zero_add,Nat.div_one,Nat.div_eq_of_lt hc,
    Nat.mod_eq_of_lt hc,Nat.add_zero,hA,hB,hp,hq,Nat.mul_comm i x.n,show 1+1 = (2 : Nat) from rfl]
  rw [hpa,hpb]
  split at hC
  next h =>
    obtain ⟨v,hv,hc'⟩ := Option.bind_eq_some_iff.mp hC
    rw [ite_eq_left h,hv,Option.bind_some,hc',Option.bind_some]
  next h => rw [ite_eq_right h,Option.some.inj hC]

private theorem packed_cell {ws : List Nat} {os : List (Option Nat)} {j : Nat}
    (hlen : ws.length = os.length)
    (hz : ∀ p ∈ os.zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2))
    (ho : os[j]? = some (some n)) :
    (Val.num (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)).part 32 j = some n := by
  have hb : ∀ w ∈ ws, w < 2^32 := by
    intro w hw
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hw
    have hi' : i < os.length := hlen ▸ (List.getElem?_eq_some_iff.mp hi).1
    have h : (os.zip ws)[i]? = some (os[i],w) :=
      List.getElem?_zip_eq_some.mpr ⟨List.getElem?_eq_getElem hi',hi⟩
    exact (hz _ (List.mem_of_getElem? h)).1
  have hj : j < ws.length := hlen.symm ▸ (List.getElem?_eq_some_iff.mp ho).1
  have hw := List.getElem?_eq_getElem hj
  have h : (os.zip ws)[j]? = some (some n,ws[j]) := List.getElem?_zip_eq_some.mpr ⟨ho,hw⟩
  have he := (hz _ (List.mem_of_getElem? h)).2
  simp only [Option.all_some,beq_iff_eq] at he
  simp only [Val.part,bits_pack ws hb _ _ hw,he]

/-- One cell of the recorded destination write, from the recorded A, B, and optional C reads. No assumption on the rest of the result is needed. -/
theorem cell {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}
    {k : MmaKind} {d sa sb i en : Src R} {o : Nat} {aT : Option Nat} {ms : List (Src R)}
    {cs : List (List Val × List Nat)} {fa fb fd : List L} {oa ob : AsyncOperand} {pos D : Nat}
    (hp : env.pair = none) (hx : env.mmaOf s k d o sa aT sb i ms en = some x)
    (hs : Instr.step env s (.mma k d o sa aT sb i ms en) cs = some (r,s'))
    (hf : x.arith env.arch = some f) (hrows : x.rows = List.range x.m)
    (hr : row < x.m) (hc : col < x.n)
    (hA : (r.unit[0]?).bind (·[0]?) = some ⟨fa,.read .weak (.feed oa) A⟩)
    (hB : (r.unit[0]?).bind (·[1]?) = some ⟨fb,.read .weak (.feed ob) B⟩)
    (hD : (r.unit[0]?).bind (·[pos]?) = some ⟨fd,.write .weak D⟩)
    (ha : ∀ k < x.kind.k, A.part (8*x.kind.bytes) (x.kind.k*row+k) = some (a k))
    (hb : ∀ k < x.kind.k, B.part (8*x.kind.bytes) (x.kind.k*col+k) = some (b k))
    (hC : if x.accumulate then ∃ (C : Val) (fp : List L) (op : AsyncOperand),
      (r.unit[0]?).bind (·[2]?) = some ⟨fp,.read .weak (.feed op) C⟩ ∧
      C.part 32 (x.n*row+col) = some c else c = 0)
    (hout : f ⟨(List.range x.kind.k).map a,Numerics.operand_length⟩
      ⟨(List.range x.kind.k).map b,Numerics.operand_length⟩ c = some n) :
    (Val.num D).part 32 (x.n*row+col) = some n := by
  obtain ⟨-,vs,ws,-,g,hg,rd,-,ds,-,-,hlen,hz,rfl,-⟩ := mmaStep_cases hp hx hs
  obtain rfl := Option.some.inj (hf.symm.trans hg)
  simp only [List.getElem?_cons_zero,Option.bind_some] at hA hB hC hD
  let reads : List (Access L Nat .unit) :=
    (rd.zip vs).map fun ((fp,op),v) => ⟨fp,.read .weak (.feed op) v⟩
  let write : List (Access L Nat .unit) :=
    if ds.isEmpty then [] else [⟨ds,.write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]
  have read {j : Nat} {fp : List L} {op : AsyncOperand} {v : Val}
      (hv : (reads ++ write)[j]? = some ⟨fp,.read .weak (.feed op) v⟩) : vs[j]? = some v := by
    by_cases hj : j < reads.length
    · rw [List.getElem?_append_left hj] at hv
      unfold reads at hv
      rw [List.getElem?_map] at hv
      obtain ⟨⟨⟨_,_⟩,_⟩,he,he'⟩ := Option.map_eq_some_iff.mp hv
      cases he'
      exact (List.getElem?_zip_eq_some.mp he).2
    · rw [List.getElem?_append_right (by omega)] at hv
      have hm := List.mem_of_getElem? hv
      unfold write at hm
      split at hm <;> simp at hm
  have hcin : (if x.accumulate then (vs[2]?).bind (·.part 32 (x.n*row+col)) else some 0) = some c := by
    split at hC
    next h =>
      obtain ⟨C,fp,op,hC,he⟩ := hC
      rw [ite_eq_left h,read hC]
      exact he
    next h => rw [ite_eq_right h,hC]
  have hi : (x.rows)[row]? = some row := by rw [hrows,List.getElem?_range hr]
  have ho := outs_cell (f := f) hi hc (read hA) (read hB) ha hb hcin
  rw [hout] at ho
  rcases List.mem_append.mp (List.mem_of_getElem? hD) with h | h
  · simp at h
  · split at h
    · contradiction
    · simp at h
      obtain ⟨-,rfl⟩ := h
      exact packed_cell hlen hz ho

#print axioms cell

end Mma
end Lachesis
