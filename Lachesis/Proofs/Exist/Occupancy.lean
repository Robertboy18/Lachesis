import Proofs.Exist.Fit

/-!
# A grant cannot make room

A stopped leader may have taken its units before waiting to pass on
the address. This cannot enable another grant that was already waiting
for room. It suffices to compare the bits in the two free masks.
-/

namespace Lachesis.Exist

namespace Occupancy

private theorem used (xs : List (Nat × Nat)) (acc : BitVec allocUnits) (i : Nat) (hi : i < allocUnits) :
    (xs.foldl (fun h z => h ||| tmemUnits z.2 z.1) acc)[i] = true ↔
      acc[i] = true ∨ ∃ z ∈ xs, (tmemUnits z.2 z.1)[i] = true := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih,BitVec.getElem_or]
    simp [or_assoc]

private theorem free {s : TmemState} {i : Nat} (hi : i < allocUnits) :
    s.free[i] = false ↔ ∃ z ∈ s.sizes.zipIdx, (tmemUnits z.2 z.1)[i] = true := by
  simp [TmemState.free,BitVec.getElem_not,used]

private theorem first {b n : Nat} (hb : b < allocUnits) (hn : 0 < n) :
    (tmemUnits b n)[b] = true := by
  simp [tmemUnits,BitVec.getElem_eq_testBit_toNat,Nat.testBit_mod_two_pow,hb,
    Nat.testBit_mul_two_pow,hn]

private theorem subset {s : TmemState} {b k : Nat} (hk : 0 < k) (fit : s.fits b k)
    (i : Nat) (hi : i < allocUnits) (used : s.free[i] = false) :
    (TmemState.mk (s.sizes.set b k) k).free[i] = false := by
  simp only [TmemState.fits,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at fit
  have hb : b < allocUnits := by omega
  have atBase : s.free[b] = true := by
    have h := congrArg (fun x : BitVec allocUnits => x[b]) fit.2
    simpa [first hb hk] using h
  obtain ⟨⟨n,j⟩,hz,bit⟩ := (free hi).mp used
  have ne : b ≠ j := by
    rintro rfl
    have hn : 0 < n := by
      by_contra! bad
      have he : n = 0 := Nat.eq_zero_of_le_zero bad
      simp [he,tmemUnits] at bit
    have contra : s.free[b] = false := (free hb).mpr ⟨(n,b),hz,first hb hn⟩
    rw [contra] at atBase
    cases atBase
  apply (free hi).mpr
  refine ⟨(n,j),List.mem_zipIdx_iff_getElem?.mpr ?_,bit⟩
  change (s.sizes.set b k)[j]? = some n
  rw [List.getElem?_set_ne ne]
  exact List.mem_zipIdx_iff_getElem?.mp hz

/-- Every later fit was available before this allocation, including
when the update is undefined and the memory retains the old value. -/
theorem take {s : TmemState} {b k : Nat} (hk : 0 < k) (fit : s.fits b k) :
    ∃ t, ((Upd.alloc b k).eval (.tmem s)).getD (.tmem s) = .tmem t ∧
      ∀ j n, t.fits j n → s.fits j n := by
  simp only [Upd.eval]
  split
  · refine ⟨_,rfl,fun j n h => ?_⟩
    simp only [TmemState.fits,Bool.and_eq_true,beq_iff_eq] at h ⊢
    refine ⟨h.1,BitVec.eq_of_getElem_eq ?_⟩
    intro i hi
    rw [BitVec.getElem_and]
    cases hx : s.free[i] with
    | true => simp
    | false =>
      have he := congrArg (fun x : BitVec allocUnits => x[i]) h.2
      simpa [subset hk fit i hi hx] using he
  · exact ⟨s,rfl,fun _ _ h => h⟩

end Occupancy

end Lachesis.Exist
