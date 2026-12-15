import Proofs.SealKV.Code

/-! Index arithmetic for the narrow merge's launch, rows and piece loops. -/

namespace Lachesis.SealKV

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {s : Shape}

abbrev Thread (ℓ : KLaunch) := Fin ℓ.nctas × Fin ℓ.nthreads

def linear (t : Thread ℓ) : Nat := 256 * t.1.val + t.2.val
def row (t : Thread ℓ) : Nat := linear t / 32
def lane (t : Thread ℓ) : Nat := t.2.val % 32

theorem linear_lt (hc : Contract ℓ d s) (t : Thread ℓ) : linear t < 2^31 := by
  have h1 := t.1.isLt
  have h2 := t.2.isLt
  have hr := hc.gridRange
  simp only [KLaunch.nctas,hc.grid,PTX.vol,Nat.mul_one] at h1
  simp only [KLaunch.nthreads,hc.block,PTX.vol,Nat.mul_one] at h2
  unfold linear
  omega

theorem row_lane (t : Thread ℓ) : 256 * row t + 8 * lane t = 8 * linear t := by
  unfold row lane linear
  omega

theorem linear_injective (hc : Contract ℓ d s) {t u : Thread ℓ} (h : linear t = linear u) : t = u := by
  have ht := t.2.isLt
  have hu := u.2.isLt
  simp only [KLaunch.nthreads,hc.block,PTX.vol,Nat.mul_one] at ht hu
  unfold linear at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem rows_lt (hc : Contract ℓ d s) : rows ℓ < 2^31 := by have := hc.gridRange; omega

theorem group_pos (hc : Contract ℓ d s) : 0 < group ℓ := hc.rowShape.2.2.1

theorem heads_pos (hc : Contract ℓ d s) : 0 < heads ℓ := hc.rowShape.2.1

theorem groups_le (hc : Contract ℓ d s) : heads ℓ * group ℓ ≤ rows ℓ := by
  rw [hc.rowShape.2.2.2]
  exact Nat.le_mul_of_pos_left _ hc.rowShape.1

theorem group_le (hc : Contract ℓ d s) : group ℓ ≤ rows ℓ :=
  (Nat.le_mul_of_pos_left _ (heads_pos hc)).trans (groups_le hc)

theorem heads_le (hc : Contract ℓ d s) : heads ℓ ≤ rows ℓ :=
  (Nat.le_mul_of_pos_right _ (group_pos hc)).trans (groups_le hc)

def remRow (ℓ : KLaunch) (r : Nat) : Nat := r % (heads ℓ * group ℓ)
def kvHead (ℓ : KLaunch) (r : Nat) : Nat := remRow ℓ r / group ℓ

theorem batch_lt (hc : Contract ℓ d s) {r : Nat} (hr : r < rows ℓ) : batch ℓ r < s.batches := by
  apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos (heads_pos hc) (group_pos hc))).mpr
  simpa only [← hc.rowShape.2.2.2] using hr

theorem kvHead_lt (hc : Contract ℓ d s) (r : Nat) : kvHead ℓ r < heads ℓ := by
  apply (Nat.div_lt_iff_lt_mul (group_pos hc)).mpr
  exact Nat.mod_lt _ (Nat.mul_pos (heads_pos hc) (group_pos hc))

theorem headRow_eq (hc : Contract ℓ d s) (r : Nat) :
    headRow ℓ r = batch ℓ r * heads ℓ + kvHead ℓ r := by
  have h : r = batch ℓ r * heads ℓ * group ℓ + remRow ℓ r := by
    rw [Nat.mul_assoc]
    simpa only [batch,remRow,Nat.mul_comm (heads ℓ * group ℓ)] using
      (Nat.div_add_mod r (heads ℓ * group ℓ)).symm
  unfold headRow
  conv_lhs => rw [h]
  rw [Nat.mul_comm (batch ℓ r * heads ℓ) (group ℓ), Nat.mul_add_div (group_pos hc)]
  rfl

theorem query_eq (ℓ : KLaunch) (r : Nat) :
    query ℓ r = remRow ℓ r - kvHead ℓ r * group ℓ := by
  have h : r = batch ℓ r * heads ℓ * group ℓ + remRow ℓ r := by
    rw [Nat.mul_assoc]
    simpa only [batch,remRow,Nat.mul_comm (heads ℓ * group ℓ)] using
      (Nat.div_add_mod r (heads ℓ * group ℓ)).symm
  unfold query kvHead
  conv_lhs => rw [h]
  rw [Nat.mul_comm (batch ℓ r * heads ℓ) (group ℓ), Nat.mul_add_mod]
  have hmod := Nat.div_add_mod (remRow ℓ r) (group ℓ)
  rw [Nat.mul_comm (group ℓ)] at hmod
  omega

theorem headRow_bound (hc : Contract ℓ d s) {r : Nat} (hr : r < rows ℓ) :
    headRow ℓ r < s.batches * heads ℓ ∧ 4 * headRow ℓ r < 2^31 := by
  have h1 := batch_lt hc hr
  have h2 := kvHead_lt hc r
  have h3 := Nat.mul_le_mul_right (heads ℓ) (Nat.succ_le_of_lt h1)
  have h5 : s.batches * heads ℓ ≤ rows ℓ := by
    rw [hc.rowShape.2.2.2, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (group_pos hc)
  have h6 := hc.gridRange
  rw [Nat.succ_mul] at h3
  rw [headRow_eq hc]
  omega

theorem slot_lt (hc : Contract ℓ d s) {r p : Nat} (hr : splitRow ℓ r)
    (hp : p < pieceCount ℓ (headRow ℓ r)) : pieceSlot ℓ (headRow ℓ r) p < 2 * s.warps := by
  obtain ⟨hfs,hw⟩ := hc.pieces r hr
  unfold pieceSlot
  split <;> omega

theorem pieceRow_lt (hc : Contract ℓ d s) {r p : Nat} (hr : splitRow ℓ r)
    (hp : p < pieceCount ℓ (headRow ℓ r)) :
    pieceRow ℓ r p < 2 * s.warps * group ℓ := by
  have h1 := Nat.mul_le_mul_right (group ℓ) (Nat.succ_le_of_lt (slot_lt hc hr hp))
  have h2 := Nat.mod_lt r (group_pos hc)
  unfold pieceRow query
  rw [Nat.succ_mul] at h1
  omega

theorem arg_lt (hd : Decoded d) (hc : Contract ℓ d s) {i base k al : Nat}
    (hi : layout[i]? = some (base,k,al)) : ℓ.arg i < 256 ^ k := by
  have hd' := congrArg (·[i]?) hd.layout
  rw [List.getElem?_map, hi] at hd'
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hd'
  have hn : i < ℓ.args.length := by
    rw [hc.admits.2.2.1]
    exact (List.getElem?_eq_some_iff.mp hv).1
  have hzip : (v,ℓ.arg i) ∈ d.params.zip ℓ.args := by
    apply List.mem_of_getElem?
    rw [List.getElem?_zip_eq_some]
    exact ⟨hv,by simp [KLaunch.arg,hn]⟩
  have hs : v.size = k := congrArg (fun p : Nat × Nat × Nat => p.2.1) he
  simpa [hs] using hc.admits.2.2.2.1 _ _ hzip

theorem buffer_limit (hc : Contract ℓ d s) {p n : Nat} (h : ℓ.Buffer p n) :
    p+n ≤ 2^64 := by
  obtain ⟨A,hA,_,hh⟩ := h
  exact hh.trans (hc.admits.2.2.2.2.1 A hA)

theorem sdiv32_eq {x y : Nat} (hx : x < 2^31) (hy : y < 2^31) :
    AluOp.apply (.div 32 true) [x,y] = x/y := by
  simp only [AluOp.apply, toInt_small hx, toInt_small hy, ← Int.ofNat_tdiv, ofInt_natCast]
  exact Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (by omega))

theorem roundFour {n : Nat} (hn : n < 2^31) : n &&& 2147483644 = n / 4 * 4 := by
  have hm' : (2147483644 : Nat) = ((2^29-1) <<< 2) := by decide
  rw [hm', show n / 4 * 4 = (n >>> 2) <<< 2 by simp [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  by_cases h : 2 ≤ i
  · have hi : 2 + (i-2) = i := by omega
    simp only [h,decide_true,Bool.true_and,hi]
    by_cases hi' : i < 31
    · have hbit : (2^29-1 : Nat).testBit (i-2) = true := by
        rw [Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      rw [hbit,Bool.and_true]
    · have hbit : n.testBit i = false := Nat.testBit_eq_false_of_lt (hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hbit,Bool.false_and]
  · simp [h]

end Lachesis.SealKV
