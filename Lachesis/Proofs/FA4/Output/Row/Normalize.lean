import Proofs.FA4.Output.Row.Induction
import Proofs.FA4.Output.Row.Finish

/-!
# Normalization at the last saved reference

The common factor removed from the sums cancels in attention and
contributes the linear term to the logarithm. The reference only
has to be an actual approximate score. It may lag the peak.
-/

namespace Lachesis.FA4.Out.Online

open Finset (range)

variable {δ : Precision} {B n : Nat} {s v : Nat → ℝ} {κ M r l o O A L : ℝ}

private theorem shifted (hn : n ≤ 128*B) (s v : Nat → ℝ) (r : ℝ) :
    (∑ k ∈ range (128*B), mass n s r k*v k) =
      (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / 2^r := by
  rw [← Finset.sum_subset (Finset.range_mono hn) (f := fun k => mass n s r k*v k)
    (fun k _ hk => by simp [mass,show ¬k < n from mt Finset.mem_range.mpr hk]),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mass,ite_eq_left (Finset.mem_range.mp hk),Real.rpow_sub (by norm_num)]
  ring

private theorem reference (hu : κ ≤ 2^10)
    (hr : ∃ j < n, |r-s j| ≤ 80/2^24*κ) :
    0.996 ≤ (∑ k ∈ range n, (2:ℝ)^(s k)) / 2^r := by
  obtain ⟨j,hj,he⟩ := hr
  have h₀ : Real.log 2 ≤ 0.694 := by linarith [(abs_le.mp Real.log_two_near_10).2]
  have h₁ : -0.005 ≤ s j-r := by linarith [(abs_le.mp he).2]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.log_pos (by norm_num : (1:ℝ)<2)).le
  have h₃ : (2:ℝ)^(s j) ≤ ∑ k ∈ range n, (2:ℝ)^(s k) :=
    Finset.single_le_sum (f := fun k => (2:ℝ)^(s k)) (fun _ _ => by positivity) (Finset.mem_range.mpr hj)
  refine le_trans ?_ (div_le_div_of_nonneg_right h₃ (by positivity : (0:ℝ) ≤ 2^r))
  rw [← Real.rpow_sub (by norm_num),Real.rpow_def_of_pos (by norm_num)]
  linarith only [h₀,h₂,Real.add_one_le_exp (Real.log 2*(s j-r))]

/-- A weighted mean lies in the interval given by the mean of the
magnitudes, which in turn is at most any uniform bound. -/
theorem exact_range {w : Nat → ℝ} (hn : 0 < n) (hw : ∀ j < n, 0 < w j)
    (hv : ∀ j < n, |v j| ≤ M) :
    let Z := ∑ j ∈ range n, w j
    let A := (∑ j ∈ range n, w j * |v j|) / Z
    |(∑ j ∈ range n, w j * v j) / Z| ≤ A ∧ A ≤ M := by
  have hp : 0 < ∑ k ∈ range n, w k :=
    Finset.sum_pos (fun _ hk => hw _ (Finset.mem_range.mp hk)) ⟨0,Finset.mem_range.mpr hn⟩
  dsimp only
  constructor
  · rw [abs_div,abs_of_pos hp]
    refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) hp.le
    exact Finset.sum_congr rfl fun j hj => by rw [abs_mul,abs_of_pos (hw _ (Finset.mem_range.mp hj))]
  · rw [div_le_iff₀ hp,mul_comm M,Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    have h := Finset.mem_range.mp hj
    exact mul_le_mul_of_nonneg_left (hv _ h) (hw _ h).le

theorem normalized (h : Steps δ n s v κ M B 0 r l o) (hn : n ≤ 128*B)
    (hb : B ≤ 8192) (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M)
    (hv : ∀ j < n, |v j| ≤ M) (hr : ∃ j < n, |r-s j| ≤ 80/2^24*κ)
    (hO : O = (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hA : A = (∑ k ∈ range n, (2:ℝ)^(s k)*|v k|) / ∑ k ∈ range n, (2:ℝ)^(s k))
    (hL : L = Real.log (∑ k ∈ range n, (2:ℝ)^(s k))) :
    ∃ W N U Z, Acc δ B M W N U l o ∧ Totals B κ W Z l ∧ (|O| ≤ A ∧ A ≤ M) ∧
      |N-O*Z| ≤ (0.000106+0.0000035*κ)*(A*Z) + 1/2^30*M ∧
      U ≤ 1.004*(A*Z) + 1/2^30*M ∧ L = Real.log 2*r + Real.log Z := by
  have hn' : 0 < n := by obtain ⟨j,hj,_⟩ := hr; omega
  have hp : 0 < ∑ k ∈ range n, (2:ℝ)^(s k) :=
    Finset.sum_pos (fun _ _ => by positivity) ⟨0,Finset.mem_range.mpr hn'⟩
  have hq : 0 < (2:ℝ)^r := by positivity
  obtain ⟨W,N,U,ha,hw,hc⟩ := h.invariant hb hk hu hm hv
  obtain ⟨hW,hN,hU⟩ := hc Transport.one
  have h₁ := shifted hn s (fun _ => 1) r
  simp only [mul_one] at h₁
  have cancel (v : Nat → ℝ) :
      (∑ k ∈ range n, (2:ℝ)^(s k)*v k) / 2^r =
        ((∑ k ∈ range n, (2:ℝ)^(s k)*v k) / ∑ k ∈ range n, (2:ℝ)^(s k)) *
          ((∑ k ∈ range n, (2:ℝ)^(s k)) / 2^r) := by
    rw [← mul_div_assoc,div_mul_cancel₀ _ hp.ne']
  simp only [add_zero,Nat.zero_add,one_mul,h₁,shifted hn s v r,shifted hn s (fun j => |v j|) r,
    cancel v,cancel (fun j => |v j|),← hO,← hA] at hW hN hU
  have hb' : (B:ℝ) ≤ 8192 := by exact_mod_cast hb
  have he : |O| ≤ A ∧ A ≤ M := by
    rw [hO,hA]
    exact exact_range hn' (w := fun k => (2:ℝ)^(s k)) (fun _ _ => by positivity) hv
  have ht := mul_le_mul_of_nonneg_right
    (show (128*B:ℝ)/2^50 ≤ 1/2^30 by linarith only [hb']) hm
  refine ⟨W,N,U,_,ha,⟨?_,hb',hk,hu,reference hu hr,?_,?_,?_⟩,he,?_,?_,?_⟩
  · exact_mod_cast (by omega : 1 ≤ B)
  · linarith only [hw,hb']
  · linarith only [hW,hb']
  · linarith only [ha.sum,hb']
  · exact hN.trans (add_le_add_right ht _)
  · have hz := mul_nonneg ((abs_nonneg _).trans he.1) (div_pos hp hq).le
    linarith only [(abs_le.mp hU).2,ht,hz,mul_le_mul_of_nonneg_right hu hz]
  · rw [hL,Real.log_div hp.ne' hq.ne',Real.log_rpow (by norm_num)]
    ring

#print axioms exact_range
#print axioms normalized

end Lachesis.FA4.Out.Online

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16)

variable {ℓ : KLaunch} {d : KDecoded} {i e h b : Nat} {κ M : ℝ}

/-- The exact weighted magnitude lies below every column bound. -/
theorem meanAbsV_le {f : Float.Fmt} {n : Nat} (hn : 0 < n) (hv : ∀ j < n, |input f ℓ d 7 j e h b| ≤ M) :
    meanAbsV f ℓ d n i e h b ≤ M :=
  (Online.exact_range hn (w := fun j => weight f ℓ d i j h b)
    (fun j _ => Real.rpow_pos_of_pos (by norm_num) _) hv).2

/-- Passing from the weighted magnitude to a column bound loses only
the information about the distribution of the weights. -/
theorem Precision.error_column (δ : Precision) (B : Nat) {A : ℝ} (hk : 0 ≤ κ) (ha : A ≤ M) :
    δ.error B κ A M ≤ δ.error B κ M M := by
  have hu := δ.lower
  have hb := δ.budget
  have : 0 ≤ δ.base := by linarith only [hu,hb]
  unfold Precision.error
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) le_rfl) le_rfl

/-- Recover the original column-maximum error estimate from the weighted one. -/
theorem error_le_epsO (hn : 0 < seqK ℓ) (hk : 0 ≤ κ)
    (hv : ∀ j < seqK ℓ, |input f16 ℓ d 7 j e h b| ≤ M) :
    Precision.half.error (keys ℓ) κ (meanAbsV f16 ℓ d (seqK ℓ) i e h b) M ≤ epsO ℓ κ * M + 1/2^25 := by
  have ha := meanAbsV_le (i := i) hn hv
  have hm := (abs_nonneg _).trans (hv 0 hn)
  apply (Precision.half.error_column (keys ℓ) hk ha).trans
  unfold Precision.error epsO
  simp only [Precision.half]
  linarith only [mul_nonneg (Nat.cast_nonneg (keys ℓ)) hm]

#print axioms meanAbsV_le
#print axioms error_le_epsO

end Lachesis.FA4.Out
