import Proofs.Kit.Lines

/-!
# The router's optional histogram initialization

The count buffer has at most 560 entries. A thread beginning at index
`g` writes every `s`th entry below `e`, where the stride is at least 256.
The signed comparisons are valid under the launch's stride bound.
Consequently only the scalar loop runs, at most three times.
-/

namespace Lachesis.Router.Count

variable {g s e n j : Nat}

/-- Register 55 computes the zero-based number of the last write by
this thread. The starting slot has already passed the test at PC 53. -/
def last (g s e : Nat) : Nat :=
  let r48 := AluOp.apply (.add 32) [g,s]
  let r49 := AluOp.apply (.max 32 true) [e,r48]
  let r50 := AluOp.apply (.setp .lt 32 true) [r48,e]
  let r51 := AluOp.apply .selp [1,0,r50]
  let r52 := AluOp.apply (.add 32) [r48,r51]
  let r53 := AluOp.apply (.sub 32) [r49,r52]
  let r54 := AluOp.apply (.div 32 false) [r53,s]
  AluOp.apply (.add 32) [r54,r51]

/-- The divisor in the unsigned division at PC 61 cannot truncate to zero. -/
theorem div_unspec (x : Nat) (hs : 256 ≤ s) (hw : s < 2^32) :
    AluOp.unspec (.div 32 false) [x,s] = none := by
  simp only [AluOp.unspec,Nat.mod_eq_of_lt hw,ite_eq_right (show s ≠ 0 by omega)]

private theorem add {x y : Nat} (h : x+y < 2^32) :
    AluOp.apply (.add 32) [x,y] = x+y := Nat.mod_eq_of_lt h

private theorem sub {x y : Nat} (h : y ≤ x) (hx : x < 2^32) :
    AluOp.apply (.sub 32) [x,y] = x-y := by
  rw [AluOp.apply,← Int.ofNat_sub h,ofInt_natCast,Nat.mod_eq_of_lt (by omega)]

private theorem div {x : Nat} (hx : x < 2^32) (hs : s < 2^32) :
    AluOp.apply (.div 32 false) [x,s] = x / s := by
  simp only [AluOp.apply,Bool.false_eq_true,↓reduceIte,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hs]

theorem last_eq (hg : g < e) (hs : 256 ≤ s) (hw : s + e ≤ 2^31) :
    last g s e = (e - (g+1)) / s := by
  have eg : g+s < 2^31 := by omega
  have ee : e < 2^31 := by omega
  have m : AluOp.apply (.max 32 true) [e,g+s] = max e (g+s) := by
    simp only [AluOp.apply,Cmp.on,Cmp.test,↓reduceIte,toInt_small eg,toInt_small ee,
      decide_eq_true_eq,Int.ofNat_lt]
    split <;> omega
  have b : AluOp.apply .selp [1,0,AluOp.apply (.setp .lt 32 true) [g+s,e]] =
      if g+s < e then 1 else 0 := by
    rw [setp_s32 eg ee]
    simp only [AluOp.apply,Cmp.test,decide_eq_true_eq,Int.ofNat_lt]
    split_ifs <;> simp_all
  simp only [last,add (show g+s < 2^32 by omega),m,b]
  split
  · rename_i h
    have hq := Nat.div_le_self (e - (g+s+1)) s
    rw [max_eq_left h.le,add (x := g+s) (by omega),sub (by omega) (by omega),div (by omega) (by omega),
      add (by omega)]
    rw [show e - (g+1) = e - (g+s+1) + s by omega,Nat.add_div_right _ (by omega)]
  · rw [max_eq_right (by omega),add (x := g+s) (by omega),Nat.add_zero,sub le_rfl (by omega),
      Nat.sub_self,div (by omega) (by omega),Nat.zero_div,add (by omega),Nat.add_zero,
      Nat.div_eq_of_lt (by omega)]

theorem bounds (hg : g < e) (hs : 256 ≤ s) (he : e ≤ 560) (hw : s + e ≤ 2^31) :
    last g s e ≤ 2 ∧ g + last g s e * s < e := by
  rw [last_eq hg hs hw]
  have hq : (e - (g+1)) / s < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have h := Nat.div_mul_le_self (e - (g+1)) s
  omega

/-- PCs 63–65 enter the scalar loop. -/
theorem enter (hn : n ≤ 2) :
    AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [n,3],3] = 0 := by
  interval_cases n <;> decide +kernel

/-- PCs 69–71 count upward from the two's complement of the trip count. -/
theorem neg (hn : n ≤ 2) :
    AluOp.apply (.neg 32) [AluOp.apply (.and 32) [AluOp.apply (.add 32) [n,1],3]] =
      2^32 - (n+1-0) := by
  interval_cases n <;> decide +kernel

/-- The increment at PC 75 wraps to zero after the final store. -/
theorem increment (hn : n ≤ 2) (hj : j ≤ n) :
    AluOp.apply (.add 32) [2^32 - (n+1-j),1] =
      if j < n then 2^32 - (n+1-(j+1)) else 0 := by
  rw [AluOp.apply]
  split <;> omega

theorem loop (hn : n ≤ 2) (hj : j ≤ n) :
    AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [2^32 - (n+1-j),1],0] =
      if j < n then 1 else 0 := by
  rw [increment hn hj]
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,↓reduceIte,bne_iff_ne]
  split_ifs <;> omega

/-- PCs 78–79 skip the unrolled loop. -/
theorem leave (hn : n ≤ 2) :
    AluOp.apply (.setp .lt 32 false) [n,3] = 1 := by
  interval_cases n <;> decide +kernel

#print axioms bounds
#print axioms enter
#print axioms neg
#print axioms loop
#print axioms leave

end Lachesis.Router.Count
