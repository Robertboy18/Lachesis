import Proofs.FA4.Flow.Rows
import Proofs.Kit.Lines

/-! # A valid row reaches its LSE store

The signed guard of K:fa4-1cta:5444–5461 tests the remaining count in
each half. For a requested row this count fits in a positive signed
word, using the host's bound on the query sequence.
-/

namespace Lachesis.FA4.Out.Log

open Lachesis.Front Lachesis.Flow

theorem keep {ℓ : KLaunch} {ρ : Valuation} {q k r : Nat}
    (hq : seqQ ℓ < 2^31) (hk : k < 2) (hr : r < 128)
    (hrow : 256*q + (128*k+r) < seqQ ℓ)
    (hv : ρ 6 = q) (hseq : (paramTerm 262144 0 4).eval ρ = seqQ ℓ) :
    (Cut.skipRow k r).eval ρ = 0 := by
  have hbase : Cut.rowBase.eval ρ = 256*q := by
    change (ρ 6 <<< 8) % 2^32 = _
    rw [hv,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega : q*2^8 < 2^32)]
    exact Nat.mul_comm ..
  have hr32 := toInt_small (show r < 2^31 by omega)
  change (Cut.skipRow k r).eval ρ = 0
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
    simp only [Cut.skipRow,Nat.one_ne_zero,↓reduceIte,Term.eval,hseq,hbase,AluOp.apply,
      Cmp.on,Cmp.test,decide_eq_true_eq,hr32] <;>
    apply ite_eq_right <;> unfold toInt ofInt <;> split <;> omega

theorem guard {ℓ : KLaunch} {c i k r : Nat} (hq : seqQ ℓ < 2^31)
    (hk : k < 2) (hr : r < 128)
    (hrow : 256*query ℓ (work ℓ c i) + (128*k+r) < seqQ ℓ) (base j : Nat) :
    (Cut.skipRow k r).eval (Cut.env ℓ base c i j) = 0 := by
  exact keep hq hk hr hrow rfl (eval_param ..)

#print axioms guard

end Lachesis.FA4.Out.Log
