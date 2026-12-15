import Proofs.FA4.Protocol.Inspect

/-!
# Erasing unbounded phase labels at a cut

Only parity and the three-way ring position survive in the actual
operands of an instruction. The MMA role uses the previous ring index
as well. Adding a period keeps this subtraction away from zero.
-/

namespace Lachesis.FA4.Protocol

open Site
open Cut (Slice Frame Stage period)

variable {n k t i j pc : Nat} {w : Bool} {s : Slice}

private theorem soft_eq (w : Bool) (i j k t pc : Nat) :
    (softmax 0 (i%2) ((i*k+j)%2) t w pc).map Site.act =
      (softmax k i j t w pc).map Site.act := by
  simp only [softmax,Nat.mul_zero,Nat.zero_add,Nat.mul_one,Nat.mul_add]
  split <;> first | rfl | split <;> rfl | (simp [Site.act]; omega)

private theorem corr_eq (i j k t pc u : Nat) :
    (correction 0 (i%2) u t pc).map Site.act =
      (correction k i j t pc).map Site.act := by
  simp only [correction]
  split <;> simp [Site.act] <;> omega

private theorem epi_eq (i t pc : Nat) :
    (epilogue (i%2) t pc).map Site.act = (epilogue i t pc).map Site.act := by
  simp only [epilogue]
  split <;> simp [Site.act] <;> omega

private theorem args {x y : Nat} (h : x ≡ y [MOD 6]) :
    x%3 = y%3 ∧ (x/3+1)%2 = (y/3+1)%2 := by
  have hh : x/3 ≡ y/3 [MOD 2] := by
    rw [Nat.ModEq,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self]
    exact congrArg (· / 3) h
  exact ⟨h.of_dvd (show 3 ∣ 6 by decide),hh.add_right 1⟩

private theorem mma_args {x y : Nat} (h : x ≡ y [MOD 6]) :
    x%3 = y%3 ∧ (x/3+1+1)%2 = (y/3+1+1)%2 :=
  ⟨(args h).1,Nat.ModEq.add_right 1 (args h).2⟩

private theorem wrap (x : Nat) : 2*(x%6+6) ≡ 2*x [MOD 6] :=
  Nat.ModEq.mul_left 2 (Nat.add_modulus_modEq_iff.mpr (Nat.mod_modEq x 6))

private theorem back {x : Nat} (hx : 0 < x) : 2*(x%6+6)-1 ≡ 2*x-1 [MOD 6] := by
  apply Nat.ModEq.add_right_cancel' 1
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
  exact wrap _

private theorem load_arg (x : Nat) : 2*(x%6) ≡ 2*x [MOD 6] :=
  Nat.ModEq.mul_left 2 (Nat.mod_modEq x 6)

private theorem load_eq (w : Bool) (i j k pc : Nat) :
    (loader 0 (i%2) ((i*k+j)%6) w pc).map Site.act =
      (loader k i j w pc).map Site.act := by
  simp only [loader,Nat.mul_zero,Nat.zero_add]
  split <;> first | rfl | simp [Site.act,ring]
  all_goals first
    | omega
    | exact args (load_arg _)
    | exact args ((load_arg _).add_right _)
    | rw [(args (load_arg _)).1]
    | rw [(args ((load_arg _).add_right _)).1]

private theorem mma_eq (hst : stage k j pc 753 989) (hk : 0 < k) (w : Bool) (i : Nat) :
    (mma 0 (i%2) ((i*k+j)%6+6) w pc).map Site.act =
      (mma k i j w pc).map Site.act := by
  simp only [mma,Nat.mul_zero,Nat.zero_add]
  split <;> first | rfl | simp [Site.act,ring]
  all_goals simp [stage] at hst
  all_goals first
    | omega
    | exact mma_args (wrap _)
    | exact mma_args (back (x := i*k+j) (by omega))
    | rw [(args (wrap _)).1]
    | rw [(args (back (x := i*k+j) (by omega))).1]

private theorem finish_eq (n k t pc : Nat) (w : Bool) :
    (finish ((Slice.last n).frame n k t w) pc).map Site.act =
      (drain n k t w pc).map Site.act := by
  fun_cases drain n k t w pc
  all_goals simp +zetaDelta [*,finish,Slice.frame,Slice.last,drain,Site.act,ring,Nat.mul_add]
  all_goals try split_ifs
  all_goals first | rfl | omega | simp [period]
  all_goals try split_ifs
  all_goals first | omega | exact args (load_arg _) | exact args ((load_arg _).add_right _)

private theorem middle_eq (hi : i < n) (hj : j ≤ k) (hk : 0 < k) (t pc : Nat) (w : Bool) :
    (middle (Slice.frame n k t w ⟨i+1,j⟩) pc).map Site.act =
      (tile k i j t w pc).map Site.act := by
  have he (lo tail : Nat) : Slice.stage n k ⟨i+1,j⟩ = part pc lo tail ↔ stage k j pc lo tail := by
    simp [Slice.stage,part,stage,show ¬n < i+1 by omega]
    split_ifs <;> simp <;> omega
  have hz : Slice.stage n k ⟨i+1,j⟩ = .peel ↔ j = 0 := by
    simp [Slice.stage,show ¬n < i+1 by omega]
    split_ifs <;> simp_all
  simp only [middle,tile,Slice.frame,Nat.add_sub_cancel,he,hz]
  split_ifs <;> try rfl
  all_goals try omega
  all_goals try simp only [period]
  all_goals try split_ifs
  all_goals try omega
  all_goals first
    | exact soft_eq ..
    | exact corr_eq ..
    | exact epi_eq ..
    | exact load_eq ..
    | exact mma_eq (by assumption) hk w i

theorem action_eq (hs : s.Valid n k t) (hk : 0 < k) (pc : Nat) (w : Bool) :
    action (s.frame n k t w) pc = roleAt n k t w (s.pos pc) := by
  rcases s with ⟨_|i,j⟩
  · have hj : j = 0 := by have := hs.2.2.2; simp only at this; omega
    subst j; rfl
  by_cases hi : i < n
  · have h : Slice.stage n k ⟨i+1,j⟩ ≠ .entry ∧ Slice.stage n k ⟨i+1,j⟩ ≠ .drain := by
      simp [Slice.stage,show ¬n < i+1 by omega]
      split_ifs <;> simp
    unfold action
    rw [ite_eq_right (show (Slice.frame n k t w ⟨i+1,j⟩).stage ≠ .entry from h.1),
      ite_eq_right (show (Slice.frame n k t w ⟨i+1,j⟩).stage ≠ .drain from h.2)]
    simpa [roleAt,siteAt,Slice.pos,hi] using middle_eq hi hs.2.1 hk t pc w
  · rw [hs.end_eq (show n < i+1 by omega)]
    simpa [action,Slice.frame,Slice.last,Slice.stage,Slice.pos,roleAt,siteAt] using finish_eq n k t pc w

end Lachesis.FA4.Protocol
