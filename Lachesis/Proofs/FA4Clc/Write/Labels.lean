import Proofs.FA4Clc.Write.Decode
import Proofs.FA4Clc.Steer.Opening

/-! # Values in one interval of the output address check -/

namespace Lachesis.FA4Clc.Proof.Out
open Flow Flow.Barriers Flow.Barriers.Walk Mailbox Front

def tag (v : Stream) : Nat → Option Bool
  | 0 => none
  | m+1 => some ((v.payload m).testBit clcSuccess)

def ctx {ℓ : KLaunch} (b : Fin ℓ.nctas) (v : Stream) (m : Nat) :=
  vars ℓ (v.tile (ℓ := ℓ) b m) (v.payload (m-1))

variable {d : KDecoded} {ℓ : KLaunch} {b : Fin ℓ.nctas} {v : Stream}

theorem eligible {m : Nat} (ok : (tag v m != some false) = true) : m ≤ v.extra := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact (v.more m).mp (by simpa [tag] using ok)

theorem correct (H : Contract ℓ d) (actual : ∀ m, m ≤ v.extra → Inside ℓ.grid (v.tile (ℓ := ℓ) b m)) (m : Nat) :
    Rules.Correct (valuation ℓ 262144 (ctx (ℓ := ℓ) b v m)) (input (tag v m)).rules := by
  cases m with
  | zero => exact H.correct (actual 0 (Nat.zero_le _)) _
  | succ n =>
    let r := v.payload n
    let s := env ℓ (position r) r
    have pair : pack.eval s = r % 2^128 := by
      change cat 64 (bits r 64 64) (bits r 0 64) = _
      simp only [cat,bits,Nat.pow_zero,Nat.div_one,Nat.mod_mod]
      omega
    have bit_eq : success.eval s = (r.testBit clcSuccess).toNat := by
      rw [Nat.toNat_testBit]
      simp only [success,Term.eval,pair,bits,clcSuccess]
      omega
    change Rules.Correct s (input (some (r.testBit clcSuccess))).rules
    cases he : r.testBit clcSuccess with
    | false =>
      intro z hz
      simp [input] at hz
      subst z
      exact bit_eq.trans (by rw [he]; rfl)
    | true =>
      have ok : n < v.extra := (v.more n).mp he
      intro z hz
      simp only [input,beq_iff_eq,Option.some.injEq,Bool.true_eq_false,ite_false,
        List.cons_append,List.nil_append,List.mem_cons] at hz
      rcases hz with rfl|rfl|rfl|rfl|mem
      · exact bit_eq.trans (by rw [he]; rfl)
      · change (Term.part pack 0 32).eval s = bits r 0 32
        rw [Term.eval,pair]; unfold bits; omega
      · change (Term.part pack 32 16).eval s = bits r 32 16
        rw [Term.eval,pair]; unfold bits; omega
      · change (Term.part pack 48 16).eval s = bits r 48 16
        rw [Term.eval,pair]; unfold bits; omega
      exact H.correct (actual (n+1) ok) r z mem

end Lachesis.FA4Clc.Proof.Out
