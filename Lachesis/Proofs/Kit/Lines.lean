import Proofs.Kit.Kit

/-!
# Kernel proofs: a line's step, by instruction

Beside `Facts.lean`'s `valid_ld`, `valid_st`, `valid_alu` and `valid_exit`, what a valid step of a line is, read off the
model's `step` on the instruction (backward): a branch, guarded or not (`valid_gbra`, `valid_bra`), a load, an
`ld.global.nc` and a store of any element count (`valid_ldv`, `valid_ldNc`, `valid_stv`); and that a step exists
(forward) at an unguarded load or store whose address and sources are written and whose elements reach their bytes
(`progress_ld`, `progress_ldNc`, `progress_st`). With the numbers a 32-bit computation reads (`toInt_small`,
`setp_s32`, `setp_eq_one`, `cvt_s`, `min32`, `mulWide32`) and an index split by a divisor (`divmod_eq`).
-/

namespace Lachesis

open Lachesis.Front

set_option linter.unusedSectionVars false

variable {R L : Type} [DecidableEq R] {env : Env R L} {s s' : TState R} {r : StepOut L}

/-- An access of `m` elements names `m` footprints. -/
theorem elems_length {sp : Win} {k m n : Nat} {ls : List (List L)} (h : env.elems sp k m n = some ls) : ls.length = m := by
  simp only [Env.elems, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨-, -, h⟩ := h
  simpa using (mapM_getElem? h).1

/-- A step of a line `@p bra t`: no event, to `t` where `p` is nonzero, else to the next line. -/
theorem valid_gbra {p : R} {t v : Nat} (hc : env.code[s.pc]? = some (some (p, true), .bra t)) (hp : s.regs p = some v)
    (hv : Valid env s r s') : r = ⟨[], []⟩ ∧ (v ≠ 0 ∧ s' = { s with pc := t } ∨ v = 0 ∧ s' = s.adv) := by
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨hg, c, h⟩ | ⟨hg, rfl, rfl⟩
  · simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
    simp [Guard.eval, TState.val, hp] at hg
    exact ⟨h.1.symm, .inl ⟨hg, h.2.symm⟩⟩
  · simp [Guard.eval, TState.val, hp] at hg
    exact ⟨rfl, .inr ⟨hg, rfl⟩⟩

/-- A step of a line `bra t`: no event, to `t`. -/
theorem valid_bra {t : Nat} (hc : env.code[s.pc]? = some (none, .bra t)) (hv : Valid env s r s') :
    r = ⟨[], []⟩ ∧ s' = { s with pc := t } := by
  obtain ⟨c, h⟩ := valid_line hc hv
  simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

/-- A step of a line `ld` of `ds.length` elements: one read of each element's bytes, at one stage, the values and
numbers `cs` loaded set in `ds` in turn (`loadStep`). -/
theorem valid_ldv {sem : Strength Rd} {sp : Win} {k : Nat} {ds : List R} {a : Src R}
    (hc : env.code[s.pc]? = some (none, .ld sem sp k ds a)) (h : Valid env s r s') :
    ∃ (ls : List (List L)) (cs : List (Val × Nat)), env.elems sp k ds.length (s.num env a) = some ls ∧
      cs.length = ds.length ∧ (∀ c ∈ cs, Loaded k c.1 c.2) ∧
      r = ⟨[(ls.zip cs).map fun (l, v, _) => .acc ⟨l, .read sem .ret v⟩], []⟩ ∧
      s' = ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s).adv := by
  obtain ⟨cs, h⟩ := valid_line hc h
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ls, hls, ⟨⟩, hg, h⟩ := h
  rw [TState.num_of_val hx]
  simp only [Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hg h
  exact ⟨ls, cs, hls, hg.1, hg.2, h.1.symm, h.2.symm⟩

/-- A step of a line `ld.global.nc` of `ds.length` elements: one read of each element's bytes, at one stage, the
values and numbers `cs` loaded set in `ds` in turn (`loadStep`). -/
theorem valid_ldNc {k : Nat} {ds : List R} {a : Src R} (hc : env.code[s.pc]? = some (none, .ldNc k ds a))
    (h : Valid env s r s') :
    ∃ (ls : List (List L)) (cs : List (Val × Nat)), env.elems (.sp .global) k ds.length (s.num env a) = some ls ∧
      cs.length = ds.length ∧ (∀ c ∈ cs, Loaded k c.1 c.2) ∧
      r = ⟨[(ls.zip cs).map fun (l, v, _) => .acc ⟨l, .nc v⟩], []⟩ ∧ s' = ((ds.zip cs).foldl (fun t (d, _, n) => t.set d n) s).adv := by
  obtain ⟨cs, h⟩ := valid_line hc h
  simp only [Instr.step, loadStep, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, ls, hls, ⟨⟩, hg, h⟩ := h
  rw [TState.num_of_val hx]
  simp only [Option.guard_eq_some', Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hg h
  exact ⟨ls, cs, hls, hg.1, hg.2, h.1.symm, h.2.symm⟩

/-- A step of a line `st` of `xs.length` sources: one write of each element's bytes, its source's value `ns` on its
width, at one stage. -/
theorem valid_stv {sem : Strength Wr} {sp : Win} {k : Nat} {a : Src R} {xs : List (Src R)}
    (hc : env.code[s.pc]? = some (none, .st sem sp k a xs)) (h : Valid env s r s') :
    ∃ (ls : List (List L)) (ns : List Nat), env.elems sp k xs.length (s.num env a) = some ls ∧
      xs.mapM (s.val env) = some ns ∧
      r = ⟨[(ls.zip ns).map fun (l, x) => .acc ⟨l, .write sem (x % 2 ^ (8 * k))⟩], []⟩ ∧ s' = s.adv := by
  obtain ⟨⟨⟩, h⟩ := valid_line hc h
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, ls, hls, ns, hns, h⟩ := h
  rw [TState.num_of_val hy]
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  exact ⟨ls, ns, hls, hns, h.1.symm, h.2.symm⟩

/-- **Progress at a weak load whose bytes exist**: an unguarded `ld`, its address written, reaching its elements. -/
theorem progress_ld {sem : Strength Rd} {sp : Win} {k : Nat} {ds : List R} {a : Src R} {n : Nat}
    (hc : env.code[s.pc]? = some (none, .ld sem sp k ds a)) (hf : s.fault = false) (ha : s.val env a = some n)
    (he : (env.elems sp k ds.length n).isSome) : ∃ r s', Valid env s r s' := by
  obtain ⟨lss, he⟩ := Option.isSome_iff_exists.1 he
  obtain ⟨⟨r, s'⟩, h⟩ := Option.isSome_iff_exists.1 (show (Instr.step env s (.ld sem sp k ds a)
    (ds.map fun _ => (.num 0, 0))).isSome by simp [Instr.step, loadStep, ha, he, Loaded])
  exact ⟨r, s', valid_of hc hf h⟩

/-- **Progress at an `ld.global.nc` whose bytes exist**: unguarded, its address written, reaching its elements. -/
theorem progress_ldNc {k : Nat} {ds : List R} {a : Src R} {n : Nat}
    (hc : env.code[s.pc]? = some (none, .ldNc k ds a)) (hf : s.fault = false) (ha : s.val env a = some n)
    (he : (env.elems (.sp .global) k ds.length n).isSome) : ∃ r s', Valid env s r s' := by
  obtain ⟨lss, he⟩ := Option.isSome_iff_exists.1 he
  obtain ⟨⟨r, s'⟩, h⟩ := Option.isSome_iff_exists.1 (show (Instr.step env s (.ldNc k ds a)
    (ds.map fun _ => (.num 0, 0))).isSome by simp [Instr.step, loadStep, ha, he, Loaded])
  exact ⟨r, s', valid_of hc hf h⟩

/-- **Progress at a weak store whose bytes exist**: unguarded, its address and sources written, reaching its
elements. -/
theorem progress_st {sp : Win} {k : Nat} {a : Src R} {xs : List (Src R)} {n : Nat} {vs : List Nat}
    (hc : env.code[s.pc]? = some (none, .st .weak sp k a xs)) (hf : s.fault = false) (ha : s.val env a = some n)
    (he : (env.elems sp k xs.length n).isSome) (hx : xs.mapM (s.val env) = some vs) : ∃ r s', Valid env s r s' := by
  obtain ⟨lss, he⟩ := Option.isSome_iff_exists.1 he
  obtain ⟨⟨r, s'⟩, h⟩ := Option.isSome_iff_exists.1
    (show (Instr.step env s (.st .weak sp k a xs) ()).isSome by simp [Instr.step, ha, he, hx])
  exact ⟨r, s', valid_of hc hf h⟩

/-- A number below `2^31`, read as an `.s32`: itself. -/
theorem toInt_small {x : Nat} (hx : x < 2 ^ 31) : toInt 32 x = x := by
  unfold toInt
  rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 32), ite_eq_left (by norm_num; omega)]

/-- A signed 32-bit comparison of two numbers below `2^31`: theirs. -/
theorem setp_s32 {o : Cmp} {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    AluOp.apply (.setp o 32 true) [x, y] = if o.test x y then 1 else 0 := by
  simp only [AluOp.apply, Cmp.on, toInt_small hx, toInt_small hy, ↓reduceIte]

/-- A signed 32-bit test against 1 of a number below `2^32`: whether it is 1. -/
theorem setp_eq_one {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.setp .eq 32 true) [x, 1] = if x = 1 then 1 else 0 := by
  simp only [AluOp.apply, Cmp.on, toInt, Cmp.test, ↓reduceIte]
  split_ifs <;> simp_all <;> omega

/-- A signed 32-bit number below `2^31`, widened to 64 bits (`cvt.s64.s32`): itself. -/
theorem cvt_s {k : Nat} (hk : k < 2 ^ 31) : AluOp.apply (.cvt 64 32 true) [k] = k := by
  simp only [AluOp.apply, ↓reduceIte, toInt_small hk, ofInt_natCast]
  exact Nat.mod_eq_of_lt (by omega)

/-- On nonnegative signed 32-bit inputs the two 32-bit minima agree. -/
theorem min32 (sg : Bool) {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    AluOp.apply (.min 32 sg) [x, y] = min x y := by
  have hx' := Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)
  have hy' := Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega)
  simp only [AluOp.apply, Cmp.on, Cmp.test, toInt_small hx, toInt_small hy, hx', hy',
    ite_self, decide_eq_true_eq]
  split <;> omega

/-- The signed and unsigned wide products agree on nonnegative signed 32-bit inputs. -/
theorem mulWide32 (sg : Bool) {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    AluOp.apply (.mulWide 32 sg) [x, y] = x * y := by
  have hx' := Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)
  have hy' := Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega)
  have hxy : x * y < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul hx.le hy.le) (by decide +kernel)
  simp only [AluOp.apply, product, toInt_small hx, toInt_small hy, hx', hy', ← Int.natCast_mul,
    ite_self, ofInt_natCast]
  exact Nat.mod_eq_of_lt hxy

/-- `a · N + k`, `k < N`, names `a` and `k`. -/
theorem divmod_eq {N a b k k' : Nat} (hk : k < N) (hk' : k' < N) (h : a * N + k = b * N + k') : a = b ∧ k = k' := by
  have hd : ∀ a k, k < N → (a * N + k) / N = a := fun a k hk => by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hab : a = b := by rw [← hd a k hk, h, hd b k' hk']
  subst hab
  exact ⟨rfl, by omega⟩

end Lachesis
