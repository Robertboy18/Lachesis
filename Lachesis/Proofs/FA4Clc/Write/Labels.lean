import Proofs.FA4Clc.Write.Decode
import Proofs.FA4Clc.Steer.Opening

/-! # Values in one interval of the output address check -/

namespace Lachesis.FA4Clc.Proof.Out
open Flow Flow.Barriers Flow.Barriers.Walk Mailbox Front

def tagAt (pay : Nat → Nat) : Nat → Option Bool
  | 0 => none
  | m+1 => some ((pay m).testBit clcSuccess)

def tag (v : Stream) := tagAt v.payload

def ctx {ℓ : KLaunch} (b : Fin ℓ.nctas) (v : Stream) (m : Nat) :=
  vars ℓ (v.tile (ℓ := ℓ) b m) (v.payload (m-1))

variable {d : KDecoded} {ℓ : KLaunch} {b : Fin ℓ.nctas} {v : Stream}

theorem eligible {m : Nat} (ok : (tag v m != some false) = true) : m ≤ v.extra := by
  cases m with
  | zero => exact Nat.zero_le _
  | succ m => exact (v.more m).mp (by simpa [tag,tagAt] using ok)

/-- Each interval uses just its own reply. A failure supplies only the
success bit, and a success must describe a position in the grid. -/
theorem correct_at (H : Contract ℓ d) (pay : Nat → Nat) (pts : Nat → Point)
    (first : Inside ℓ.grid (pts 0)) (next : ∀ n, pts (n+1) = position (pay n))
    (actual : ∀ n, (pay n).testBit clcSuccess → Inside ℓ.grid (position (pay n))) (m : Nat) :
    Rules.Correct (env ℓ (pts m) (pay (m-1))) (input (tagAt pay m)).rules := by
  cases m with
  | zero => exact H.correct first _
  | succ n =>
    rw [next]
    let r := pay n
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
      exact H.correct (actual n he) r z mem

theorem correct (H : Contract ℓ d) (actual : ∀ m, m ≤ v.extra → Inside ℓ.grid (v.tile (ℓ := ℓ) b m)) (m : Nat) :
    Rules.Correct (valuation ℓ 262144 (ctx (ℓ := ℓ) b v m)) (input (tag v m)).rules :=
  correct_at H v.payload (v.tile (ℓ := ℓ) b) (actual 0 (Nat.zero_le _)) (fun _ => rfl)
    (fun n h => actual (n+1) ((v.more n).mp h)) m

end Lachesis.FA4Clc.Proof.Out
