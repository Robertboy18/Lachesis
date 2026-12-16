import Proofs.FA4Clc.Output.Counts
import Proofs.FA4Clc.Paths.Plan

/-!
# Decoding the operands of a visit

All roles use the same tile decoder. Key indices count backwards
from the signed minimum, even on a nonpositive count where the
peeled copy addresses a negative row.
-/

namespace Lachesis.FA4Clc.Proof.Work

open Front Flow Flow.Barriers Flow.Barriers.Walk
open Paths (queryTerm headTerm batchTerm rowTerm keyTerm)
open Lachesis.FA4Clc.Proof.Out (Point query strip head batch)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {i z : Nat} {p : Point}

theorem argument (w : Work ℓ) (i z k : Nat) :
    (param k).eval (w.view i z) = FA4.arg ℓ k 0 4 :=
  param_at _ _

private theorem agree_env (w : Work ℓ) (i z : Nat) (p : Point) :
    Agree (w.view i z) (Out.env ℓ p 0) := by
  intro n j k h
  simp only [view,Out.env,param,parameter_eval]

variable (hc : Contract ℓ d) (hp : Inside ℓ.grid p)
    (site : w.stream.tile (ℓ:=ℓ) w.home i = p)
include hc hp site

theorem query_at (z : Nat) : queryTerm.eval (w.view i z) = query ℓ p := by
  have h := normal (hc.correct hp 0)
    (add (param 14) (Term.unary (.not 32) (.var 11))) (n:=6) (by native_decide)
  have h₁ : w.view i z 10 = Out.env ℓ p 0 11 := line_eq hc hp site
  have h₂ := agree_env w i z p
  unfold Agree at h₂
  simpa only [queryTerm,add,Term.eval,h₁,h₂] using! h

theorem batch_at (z : Nat) : batchTerm.eval (w.view i z) = batch ℓ p := by
  have h := normal (hc.correct hp 0) (Out.divide false 18 (.var 13)) (n:=8) (by native_decide)
  have h₁ : w.view i z 17 = Out.env ℓ p 0 13 := pair_eq hc hp site
  have h₂ := agree_env w i z p
  unfold Agree at h₂
  simpa only [batchTerm,Out.divide,FA4.divide,Bool.false_eq_true,ite_false,Term.eval,h₁,h₂] using! h

theorem head_at (z : Nat) : headTerm.eval (w.view i z) = head ℓ p := by
  have h := normal (hc.correct hp 0) (FA4.remainder (.var 13) (.var 8) (param 18))
    (n:=7) (by native_decide)
  have h₁ : w.view i z 17 = Out.env ℓ p 0 13 := pair_eq hc hp site
  have h₂ := agree_env w i z p
  have h₃ : batchTerm.eval (w.view i z) = Out.env ℓ p 0 8 := batch_at hc hp site z
  unfold Agree at h₂
  simpa only [headTerm,FA4.remainder,Term.eval,h₁,h₂,h₃] using! h

theorem first_query (z : Nat) : Paths.firstQuery.eval (w.view i z) = 256 * query ℓ p := by
  change (queryTerm.eval (w.view i z) <<< 8) % 2^32 = _
  have := (hc.bounds hp).1
  rw [query_at hc hp site,Nat.shiftLeft_eq]
  omega

theorem row_at {t : Nat} (ht : t < 256) (z : Nat) :
    (rowTerm t).eval (w.view i z) = 256 * query ℓ p + t := by
  change (t ||| Paths.firstQuery.eval (w.view i z)) % 2^32 = _
  have := (hc.bounds hp).1
  rw [first_query hc hp site,Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (show t < 2^8 from ht)]
  omega

def index (z : Nat) : Term := if z = 0 then .var 14 else keyTerm (z == 1)

omit hc hp site in
private theorem index_word (n z : Nat) (hz : z < 2^24)
    (hn : -(2^24) ≤ toInt 32 n ∧ toInt 32 n ≤ 2^24) :
    toInt 32 (if z = 0 then (n + 4294967295)%2^32
      else ofInt 32 (↑((n + 4294967294)%2^32 : Nat) - (z-1:Nat))) =
    toInt 32 n - 1 - (z:Int) := by
  simp only [toInt,ofInt] at *
  split_ifs at * <;> omega

theorem index_at (hz : z < 1 + w.extra i) :
    toInt 32 ((index z).eval (w.view i (z-1))) = keyBlocks ℓ (query ℓ p)-1-(z:Int) := by
  have hz' := hz.trans_le (w.total i).2
  have hn := range (valuation ℓ 262144 (fun _ => 0)) (.lit (w.endPos i))
  rw [(w.computed i).2.1] at hn
  rw [← nominal_eq hc hp site,← index_word _ _ hz' hn]
  unfold index
  split
  · exact congrArg (toInt 32) (w.before i).symm
  · have hi : (if z == 1 then Term.lit 0 else inc (.var 20)).eval (w.view i (z-1)) = z-1 := by
      simp only [beq_iff_eq]
      split
      · change 0 = _; omega
      · change (z-1-1+1)%2^32 = _; omega
    simp only [keyTerm,sub,Term.eval,hi]
    rfl

omit hc hp site in
theorem key_row (x : Nat) (hx : -(2^24) ≤ toInt 32 x ∧ toInt 32 x < 2^24) :
    toInt 32 ((AluOp.shl 32).apply [x,7]) = 128 * toInt 32 x := by
  change toInt 32 ((x <<< 7)%2^32) = _
  rw [Nat.shiftLeft_eq]
  simp only [toInt] at *
  split_ifs at * <;> omega

theorem row_key (hs : TileShape ℓ d) (hq : 256 * query ℓ p < FA4.seqQ ℓ)
    (hz : z < 1 + w.extra i) :
    toInt 32 ((Term.binary (.shl 32) (index z) (.lit 7)).eval (w.view i (z-1))) =
      128*(keyBlocks ℓ (query ℓ p)-1-(z:Int)) := by
  have hv := (w.total i).1
  rw [nominal_eq hc hp site] at hv
  simp only [Term.eval]
  rw [key_row, index_at hc hp site hz]
  rw [index_at hc hp site hz]
  rw [hs.count hq] at hv ⊢
  have := hs.endpoint hq
  have := hs.keys
  omega

#print axioms index_at
#print axioms row_key
end Lachesis.FA4Clc.Proof.Work
