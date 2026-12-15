import Proofs.FA4.Contract

/-!
# The host's round-up divider

K:fa4-1cta:45–50, :209–221. The multiplier rounds *strictly* up, even at powers of two.
Its excess times any 32-bit dividend is smaller than the denominator. The two shifts
implement one division by a power of two without forming a 33-bit sum in a register.
-/

namespace Lachesis.FA4

open Lachesis.Front

/-- The least exponent whose power of two covers the divisor. -/
def ceilLog2 (d : Nat) : Nat := if d ≤ 1 then 0 else Nat.log2 (d - 1) + 1

/-- Parameters 12 and 14, Granlund and Montgomery's round-up divider. Bytes 10 and 11
are unread. At an exact power of two the stored multiplier is 1. -/
def divider (d : Nat) : Nat :=
  let l := ceilLog2 d
  d + 2 ^ 32 * (2 ^ 32 * (2 ^ l - d) / d + 1) + 2 ^ 64 * min l 1 + 2 ^ 72 * (l - 1)

private theorem exponent {d : Nat} (hd : 0 < d) (hu : d < 2^32) :
    d ≤ 2 ^ ceilLog2 d ∧ 2 ^ ceilLog2 d < 2*d ∧ ceilLog2 d ≤ 32 := by
  unfold ceilLog2
  split
  · simp only [Nat.pow_zero]; omega
  · have h : d - 1 ≠ 0 := by omega
    obtain ⟨h₁,h₂⟩ := (Nat.log2_eq_iff h).mp rfl
    have h₃ := (Nat.log2_lt (k := 32) h).mpr (by omega)
    rw [Nat.pow_succ] at h₂ ⊢
    omega

/-- After multiplying through by d, the error still cannot cross the next multiple of D. -/
private theorem round_up {d n M D : Nat} (hd : 0 < d) (hl : D ≤ M*d)
    (hu : M*d ≤ D + d) (he : n*d < D) : n*M / D = n / d := by
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ hd
    rw [Nat.mul_right_comm, Nat.mul_assoc n]
    exact (Nat.mul_le_mul_right D (Nat.div_mul_le_self n d)).trans (Nat.mul_le_mul_left n hl)
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    rw [Nat.mul_right_comm (n/d+1), Nat.mul_assoc n]
    calc
      n * (M*d) ≤ n * (D+d) := Nat.mul_le_mul_left _ hu
      _ < (n+1)*D := by rw [Nat.mul_add, Nat.succ_mul]; omega
      _ ≤ (n/d+1)*d*D := Nat.mul_le_mul_right _ (by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ hd)

private theorem multiplier {d l : Nat} (hd : 0 < d) (hu : d < 2^32)
    (hl : d ≤ 2^l) (hh : 2^l < 2*d) :
    let m := 2^32 * (2^l - d) / d + 1
    m < 2^32 ∧ 2^32 * 2^l ≤ (2^32+m)*d ∧ (2^32+m)*d ≤ 2^32 * 2^l + d := by
  intro m
  have lo : 2^32 * (2^l - d) < m*d := by rw [Nat.mul_comm m]; exact Nat.lt_mul_div_succ _ hd
  have hi : m*d ≤ 2^32 * (2^l - d) + d := by
    rw [show m = _ + 1 from rfl, Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have hm : m < 2^32 := by
    apply Nat.lt_of_mul_lt_mul_right (a := d)
    omega
  rw [Nat.add_mul]
  omega

/-- Both shifts together divide the full product by 2^(32+l). -/
private theorem shifts {n m l : Nat} (hn : n < 2^32) (hm : m < 2^32) (hz : l = 0 → m = 1) :
    quot m (min l 1) (l-1) n = n * (2^32 + m) / (2^32 * 2^l) := by
  have ht : n*m / 2^32 ≤ n :=
    (Nat.div_le_div_right (Nat.mul_le_mul_left n hm.le)).trans_eq (Nat.mul_div_cancel _ (by decide))
  rw [← Nat.div_div_eq_div_mul, Nat.mul_add, Nat.add_comm (n * 2^32),
    Nat.add_mul_div_right _ _ (by decide)]
  unfold quot
  cases l with
  | zero => simp [hz rfl]; omega
  | succ l =>
    rw [Nat.pow_succ' (n := l), ← Nat.div_div_eq_div_mul _ 2 (2^l)]
    simp only [show min (l+1) 1 = 1 by omega, Nat.pow_one, Nat.add_sub_cancel]
    congr 1
    omega

/-- Packed divisor, width and instruction sequence, for *every* positive 32-bit divisor. -/
theorem divider_spec {d : Nat} (hd : 0 < d) (hu : d < 2^32) (pad : Nat) (hp : pad < 2^16) :
    let w := divider d + 2^80 * pad
    w < 256^12 ∧ w % 256^4 = d ∧ ∀ n < 2^32,
      quot (w / 256^4 % 256^4) (w / 256^8 % 256) (w / 256^9 % 256) n = n/d := by
  obtain ⟨hl,hh,he⟩ := exponent hd hu
  obtain ⟨hm,lo,hi⟩ := multiplier hd hu hl hh
  let l := ceilLog2 d
  let m := 2^32 * (2^l - d) / d + 1
  change m < _ at hm
  change l ≤ _ at he
  intro w
  have hw : w = d + 2^32*m + 2^64*min l 1 + 2^72*(l-1) + 2^80*pad := rfl
  refine ⟨by omega, by omega, fun n hn => ?_⟩
  rw [show w / 256^4 % 256^4 = m by omega, show w / 256^8 % 256 = min l 1 by omega,
    show w / 256^9 % 256 = l-1 by omega, shifts hn hm]
  · exact round_up hd lo hi ((Nat.mul_lt_mul_of_pos_right hn hd).trans_le (Nat.mul_le_mul_left _ hl))
  · intro hz
    simp only [m,hz,Nat.pow_zero,Nat.sub_eq_zero_of_le hd,Nat.mul_zero,Nat.zero_div]

theorem divider_of {ℓ : KLaunch} {i d pad : Nat}
    (h : ℓ.args.getD i 0 = divider d + 2^80 * pad)
    (hd : 0 < d) (hu : d < 2^32) (hp : pad < 2^16) :
    arg ℓ i 0 4 = d ∧ Divider ℓ i := by
  obtain ⟨_,he,hq⟩ := divider_spec hd hu pad hp
  simp only [Divider, arg, h, Nat.pow_zero, Nat.div_one, he, Nat.pow_one]
  exact ⟨trivial, hd, fun n hn => hq n (by omega)⟩

#print axioms divider_of

end Lachesis.FA4
