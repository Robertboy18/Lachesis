import Proofs.FA4.Schedule
import Proofs.Kit.Flow.Terms

/-! # Division and remainder of the work index -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

def divide (flip : Bool) (n m a b : Term) : Term :=
  let t := if flip then Term.binary (.mulHi 32 false) m n else Term.binary (.mulHi 32 false) n m
  let r := Term.binary (.sub 32) n t
  let u := Term.binary (.shr 32 false) r (.unary (.cvt 32 16 false) a)
  .binary (.shr 32 false) (.binary (.add 32) u t) (.unary (.cvt 32 16 false) b)

def remainder (n q d : Term) : Term := .binary (.sub 32) n (.binary (.mulLo 32) q d)

theorem divide_index {ℓ : KLaunch} {i : Nat} (hc : Divider ℓ i) {ρ : Valuation} {n m a b d : Term}
    (hn : n.eval ρ < 2^31) (hm : m.eval ρ = arg ℓ i 4 4) (ha : a.eval ρ = arg ℓ i 8 1)
    (hb : b.eval ρ = arg ℓ i 9 1) (hd : d.eval ρ = arg ℓ i 0 4) (flip : Bool) :
    (divide flip n m a b).eval ρ = n.eval ρ / arg ℓ i 0 4 ∧
    ∀ q : Term, q.eval ρ = n.eval ρ / arg ℓ i 0 4 →
      (remainder n q d).eval ρ = n.eval ρ % arg ℓ i 0 4 := by
  have hn32 : n.eval ρ < 2 ^ 32 := hn.trans (by decide)
  have sub (x y : Nat) (hx : x < 2 ^ 32) (hy : y ≤ x) :
      (AluOp.sub 32).apply [x, y] = x - y := by
    change ofInt 32 ((x : Int) - y) = x - y
    rw [← Int.natCast_sub hy, ofInt_natCast, Nat.mod_eq_of_lt ((Nat.sub_le ..).trans_lt hx)]
  constructor
  · have hm32 : m.eval ρ < 2 ^ 32 := hm ▸ Nat.mod_lt _ (by decide : 0 < 256 ^ 4)
    have byte (off : Nat) : arg ℓ i off 1 < 2 ^ 16 :=
      (Nat.mod_lt _ (by decide : 0 < 256 ^ 1)).trans (by decide)
    let t := n.eval ρ * m.eval ρ / 2 ^ 32
    have ht : t ≤ n.eval ρ := Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm (2 ^ 32) (n.eval ρ)]
      exact Nat.mul_le_mul_left _ hm32.le)
    have high : (if flip then Term.binary (.mulHi 32 false) m n
        else Term.binary (.mulHi 32 false) n m).eval ρ = t := by
      split <;> simp only [Term.eval, AluOp.apply, product, Nat.mod_eq_of_lt hn32,
        Nat.mod_eq_of_lt hm32, Nat.mul_comm (m.eval ρ) (n.eval ρ)]
      all_goals
        change ofInt 32 (t : Int) = t
        rw [ofInt_natCast, Nat.mod_eq_of_lt (ht.trans_lt hn32)]
    have shr (x s : Nat) (hx : x < 2 ^ 32) (hs : s < 2 ^ 16) :
        (AluOp.shr 32 false).apply [x, (AluOp.cvt 32 16 false).apply [s]] = x / 2 ^ s := by
      have hs32 : s < 2 ^ 32 := hs.trans (by decide)
      change (x % 2 ^ 32) >>> min (((s % 2 ^ 16) % 2 ^ 32) % 2 ^ 32) 32 = _
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hs32,
        Nat.mod_eq_of_lt hs32, Nat.shiftRight_eq_div_pow]
      rcases Nat.le_total s 32 with h | h
      · rw [Nat.min_eq_left h]
      · rw [Nat.min_eq_right h, Nat.div_eq_of_lt hx,
          Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right (by decide) h))]
    have hs : (n.eval ρ - t) / 2 ^ arg ℓ i 8 1 + t < 2 ^ 32 := by
      have h := Nat.add_le_add_right (Nat.div_le_self (n.eval ρ - t) (2 ^ arg ℓ i 8 1)) t
      rw [Nat.sub_add_cancel ht] at h
      exact h.trans_lt hn32
    have hadd : (AluOp.add 32).apply [(n.eval ρ - t) / 2 ^ arg ℓ i 8 1, t] =
        (n.eval ρ - t) / 2 ^ arg ℓ i 8 1 + t := Nat.mod_eq_of_lt hs
    simp only [divide, Term.eval, high, ha, hb]
    rw [sub _ _ hn32 ht, shr _ _ ((Nat.sub_le ..).trans_lt hn32) (byte 8), hadd, shr _ _ hs (byte 9)]
    rw [Nat.add_comm _ t]
    simpa only [quot, ← hm] using hc.2 _ hn
  · intro q hq
    let divisor := arg ℓ i 0 4
    have hp : n.eval ρ / divisor * divisor ≤ n.eval ρ := Nat.div_mul_le_self ..
    simp only [remainder, Term.eval, hq, hd]
    change (AluOp.sub 32).apply [n.eval ρ, (n.eval ρ / divisor * divisor) % 2 ^ 32] = _
    rw [Nat.mod_eq_of_lt (hp.trans_lt hn32), sub _ _ hn32 hp]
    exact Nat.sub_eq_of_eq_add (Nat.mod_add_div' ..).symm

end Lachesis.FA4
