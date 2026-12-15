import Proofs.SealKV.Statement
import Proofs.SealKV.Update
import Proofs.SealKV.Bfloat

/-!
# Numerical claim for the narrow merge

The reference uses the f32 partial outputs and base-two log-sum-exps
already stored by the preceding launch. It measures the arithmetic of
the merge. The error incurred in producing those partials is outside
the reference.

The numerical bound excludes rows whose unmasked LSEs have spread greater than 32 in base-two units.
-/

namespace Lachesis.SealKV

open Front
open Lachesis.Float (f32 bf16 f32_mul)
open scoped BigOperators

private noncomputable def value (f : Float.Fmt) (w : Nat) : ℝ :=
  ((f.ex false w).toRat : ℝ)

private def logWord (ℓ : KLaunch) (r p : Nat) : Nat := ℓ.word (lseAddr ℓ r p)
private def partialWord (ℓ : KLaunch) (r p e : Nat) : Nat := ℓ.word (opAddr ℓ r p + 4*e)

private noncomputable def weight (ℓ : KLaunch) (r p : Nat) : ℝ :=
  if logWord ℓ r p = maskedWord then 0 else (2 : ℝ) ^ value f32 (logWord ℓ r p)

private noncomputable def total (ℓ : KLaunch) (r p : Nat) (f : Nat → ℝ) : ℝ :=
  ∑ j ∈ Finset.range p, weight ℓ r j * f j

/-- The probability-weighted merge of the stored partials. If all pieces
are masked, the sum of weights vanishes and the reference is zero. -/
noncomputable def exactMerge (ℓ : KLaunch) (r e : Nat) : ℝ :=
  let p := pieceCount ℓ (headRow ℓ r)
  total ℓ r p (fun j => value f32 (partialWord ℓ r j e)) / total ℓ r p (fun _ => 1)

/-- Each contributing piece supplies finite f32 inputs. The LSE spread limits
the rounding of the exponents' arguments. The partial magnitude bound keeps
every accumulation and the final BF16 conversion in range. -/
structure NumericInputs (ℓ : KLaunch) (r e : Nat) (M : ℝ) : Prop where
  magnitude : 0 ≤ M ∧ M ≤ 2^15
  count : pieceCount ℓ (headRow ℓ r) ≤ 4096
  logFinite : ∀ p < pieceCount ℓ (headRow ℓ r), logWord ℓ r p ≠ maskedWord →
    (f32.ex false (logWord ℓ r p)).fin = true
  spread : ∀ p < pieceCount ℓ (headRow ℓ r), logWord ℓ r p ≠ maskedWord →
    ∀ q < pieceCount ℓ (headRow ℓ r), logWord ℓ r q ≠ maskedWord →
      |value f32 (logWord ℓ r p) - value f32 (logWord ℓ r q)| ≤ 32
  partialFinite : ∀ p < pieceCount ℓ (headRow ℓ r), logWord ℓ r p ≠ maskedWord →
    (f32.ex false (partialWord ℓ r p e)).fin = true ∧ |value f32 (partialWord ℓ r p e)| ≤ M

private noncomputable def unit32 : ℝ := 1/2^24
private noncomputable def unitBF : ℝ := 1/2^8

private noncomputable def accumulationError (n : Nat) : ℝ :=
  (1 + 20*unit32)^n - 1

private noncomputable def normalizationError (n : Nat) : ℝ :=
  let γ := accumulationError n
  2*γ/(1-γ)

/-- Relative allowance for accumulation, the final f32 reciprocal and
multiply, and conversion to BF16. -/
noncomputable def epsO (n : Nat) : ℝ :=
  (1 + normalizationError n)*(1 + unit32)^2*(1 + unitBF) - 1

/-- Absolute allowance for subnormals in the last two formats. -/
noncomputable def floorO : ℝ := (1 + unitBF)/2^150 + 1/2^134

/-- The BF16 words read from the coherence-last writes of every complete
admitted run satisfy the merge's forward-error bound. -/
def NumericClaim (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∀ runs, (ℓ.prog d).Complete runs → (ℓ.prog d).Runs runs →
    ∀ (E : Type) (X : Exec (ids (Thread ℓ) Nat Nat Loc) E), (ℓ.prog d).Executes runs X → X.Admitted →
    ∀ r, splitRow ℓ r → ∀ e < 128, ∀ M, NumericInputs ℓ r e M →
      ∃ ls w, let last := fun ev l => l ∈ ls ∧ X.Writes ev ∧ X.In ev l ∧
          ∀ other, X.Writes other → X.In other l → ¬ X.co ev other
        (List.range 2).mapM (fun j => ℓ.allocLoc 1 (outAddr ℓ r+2*e+j)) = some ls ∧
        w < 2^16 ∧
        (∃ ev, ¬X.IsInit ev ∧ ∀ l ∈ ls, last ev l) ∧
        (∀ o, X.Returns last ls (.num o) ↔ o = w) ∧
        (bf16.ex false w).fin = true ∧
        |value bf16 w - exactMerge ℓ r e| ≤ epsO (pieceCount ℓ (headRow ℓ r)) * max M (1/2^80) + floorO

private theorem weight_nonneg (ℓ : KLaunch) (r p : Nat) : 0 ≤ weight ℓ r p := by
  unfold weight
  split <;> positivity

/-- The real reference is within the input column's magnitude for every
row, including an all-masked row. -/
theorem exactMerge_abs {ℓ : KLaunch} {r e : Nat} {M : ℝ} (h : NumericInputs ℓ r e M) :
    |exactMerge ℓ r e| ≤ M := by
  unfold exactMerge total
  simp only [mul_one]
  let ps := Finset.range (pieceCount ℓ (headRow ℓ r))
  have hn := Finset.sum_nonneg (s := ps) (fun p _ => weight_nonneg ℓ r p)
  by_cases hz : ∑ p ∈ ps, weight ℓ r p = 0
  · simp only [show Finset.range (pieceCount ℓ (headRow ℓ r)) = ps from rfl, hz, div_zero, abs_zero]
    exact h.magnitude.1
  have hp : 0 < ∑ p ∈ ps, weight ℓ r p := lt_of_le_of_ne hn (Ne.symm hz)
  change |(∑ p ∈ ps, weight ℓ r p * value f32 (partialWord ℓ r p e)) / (∑ p ∈ ps, weight ℓ r p)| ≤ M
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun p g => ?_))
  rw [abs_mul,abs_of_nonneg (weight_nonneg ℓ r p),mul_comm M]
  by_cases hm : logWord ℓ r p = maskedWord
  · simp [weight,hm]
  · exact mul_le_mul_of_nonneg_left (h.partialFinite _ (Finset.mem_range.mp g) hm).2 (weight_nonneg ℓ r p)

/-- Normalization amplifies the numerator and denominator error by at
most the reciprocal of the remaining denominator fraction. -/
theorem normalization_bound {A L a l M γ : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hγ : γ < 1) (ha : |a-A| ≤ γ*L*M) (hl : |l-L| ≤ γ*L) (hA : |A| ≤ L*M) :
    0 < l ∧ |a/l - A/L| ≤ 2*γ/(1-γ)*M := by
  have hleft : (1-γ)*L ≤ l := by linarith [(abs_le.mp hl).1]
  have hlp : 0 < l := (mul_pos (by linarith) hL).trans_le hleft
  refine ⟨hlp,?_⟩
  have hγn : 0 ≤ γ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hl) hL
  have hnum : |(a-A)*L + A*(L-l)| ≤ (2*γ*L*M)*L := by
    calc
      _ ≤ |(a-A)*L| + |A*(L-l)| := abs_add_le _ _
      _ ≤ (γ*L*M)*L + (L*M)*(γ*L) := by
        rw [abs_mul,abs_mul,abs_of_pos hL,abs_sub_comm L l]
        exact add_le_add (mul_le_mul_of_nonneg_right ha hL.le)
          (mul_le_mul hA hl (abs_nonneg _) (mul_nonneg hL.le hM))
      _ = _ := by ring
  calc
    _ = |(a-A)*L + A*(L-l)| / (l*L) := by
      rw [← abs_of_pos (mul_pos hlp hL),← abs_div]
      congr 1
      field_simp
      ring
    _ ≤ ((2*γ*L*M)*L)/(l*L) := div_le_div_of_nonneg_right hnum (by positivity)
    _ = (2*γ*M*L)/l := by
      field_simp
    _ ≤ (2*γ*M*L)/((1-γ)*L) := by
      exact div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) hL) hleft
    _ = _ := by
      have h := sub_ne_zero.mpr (ne_of_gt hγ)
      field_simp

private theorem power_bound {x : ℝ} (hx : 0 ≤ x) (n : Nat) :
    (1+x)^n*(1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ,mul_assoc]
    have ht : (1+x)*(1-(n+1)*x) ≤ 1-n*x := by
      nlinarith only [mul_nonneg (show (0:ℝ) ≤ n+1 by positivity) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans ih

theorem accumulation_budget {n : Nat} (hn : n ≤ 4096) :
    0 ≤ accumulationError n ∧ accumulationError n ≤ 1/31 := by
  have hp := power_bound (x := 20*unit32) (by norm_num [unit32]) n
  have hbound : (n:ℝ) ≤ 4096 := by exact_mod_cast hn
  have hf : (31:ℝ)/32 ≤ 1 - n*(20*unit32) := by
    norm_num [unit32]
    linarith
  have hu := (mul_le_mul_of_nonneg_left hf
    (pow_nonneg (by norm_num [unit32] : 0 ≤ (1+20*unit32 : ℝ)) n)).trans hp
  have hlo : (1:ℝ) ≤ (1+20*unit32)^n :=
    one_le_pow₀ (by norm_num [unit32])
  unfold accumulationError
  constructor <;> linarith

/-- A forward error of γ, measured against the exact running weight,
propagates through one bounded local error δ. -/
theorem accumulate_bound {a A L v α w M γ δ z : ℝ}
    (hM : 0 ≤ M) (ha : 0 ≤ α) (hw : 0 ≤ w)
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hA : |A| ≤ L*M)
    (he : |a-A| ≤ γ*L*M)
    (step : |z-(α*a+w*v)| ≤ δ*(α*|a|+w*M)) :
    |z-(α*A+w*v)| ≤ ((1+δ)*(1+γ)-1)*(α*L+w)*M := by
  have habs : |a| ≤ (1+γ)*L*M := by
    have h := (abs_sub_abs_le_abs_sub a A).trans he
    linarith
  have hlocal := (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left habs ha) (w*M)) hδ)
  have hcarry : |α*a+w*v - (α*A+w*v)| ≤ α*(γ*L*M) := by
    rw [show α*a+w*v - (α*A+w*v) = α*(a-A) by ring,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left he ha
  refine (abs_sub_le _ (α*a+w*v) _).trans ?_
  have h := add_le_add (step.trans hlocal) hcarry
  refine h.trans ?_
  have h' : 0 ≤ δ*γ*(w*M) := by positivity
  have h'' : 0 ≤ γ*(w*M) := by positivity
  nlinarith only [h',h'']

private theorem rounded_bound {x y z M δ f u g : ℝ} (hu : 0 ≤ u) (hx : |x| ≤ M)
    (hy : |y-x| ≤ δ*M + f) (hz : |z-y| ≤ u*|y|+g) :
    |z-x| ≤ ((1+δ)*(1+u)-1)*M + (1+u)*f+g := by
  have hy' : |y| ≤ (1+δ)*M+f := by
    linarith [(abs_sub_abs_le_abs_sub y x).trans hy]
  have hz' := hz.trans (add_le_add_left (mul_le_mul_of_nonneg_left hy' hu) g)
  refine (abs_sub_le _ y _).trans ((add_le_add hz' hy).trans_eq ?_)
  ring

/-- From the errors of the finished accumulators to the error in the
stored scalar, assuming the PTX scalar steps meet the stated rounding
inequalities. -/
theorem epilogue_bound {n : Nat} {A L a l r m b M : ℝ} (hn : n ≤ 4096)
    (hL : 0 < L) (hM : 0 ≤ M) (hA : |A| ≤ L*M)
    (ha : |a-A| ≤ accumulationError n * L * M) (hl : |l-L| ≤ accumulationError n * L)
    (hr : |r - 1/l| ≤ unit32 / l)
    (hm : |m-a*r| ≤ unit32 * |a*r|+1/2^150)
    (hb : |b-m| ≤ unitBF * |m|+1/2^134) :
    |b-A/L| ≤ epsO n*M + floorO := by
  have hγ := accumulation_budget hn
  obtain ⟨hlp,hnorm⟩ := normalization_bound hL hM (by linarith [hγ.2]) ha hl hA
  have href : |A/L| ≤ M := by
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL]
    simpa only [mul_comm] using hA
  have hrec : |a*r-a/l| ≤ unit32 * |a/l|+0 := by
    rw [show a*r-a/l = a*(r-1/l) by ring,abs_mul,add_zero,abs_div,abs_of_pos hlp]
    refine (mul_le_mul_of_nonneg_left hr (abs_nonneg a)).trans_eq ?_
    ring
  have hu : 0 ≤ unit32 := by norm_num [unit32]
  have hv : 0 ≤ unitBF := by norm_num [unitBF]
  have h₁ := rounded_bound hu href (show |a/l-A/L| ≤ normalizationError n*M+0 by simpa [normalizationError] using hnorm) hrec
  rw [mul_zero,add_zero,add_zero] at h₁
  have h₂ := rounded_bound hu href (by simpa only [add_zero] using h₁ : |a*r-A/L| ≤ _*M+0) hm
  rw [mul_zero,add_zero] at h₂
  have h₃ := rounded_bound hv href h₂ hb
  refine h₃.trans_eq ?_
  unfold epsO floorO
  ring

private def scores (ℓ : KLaunch) (r p : Nat) : Set Nat :=
  {w | w = maskedWord ∨ ∃ j < p, w = logWord ℓ r j}

private theorem scores_succ (ℓ : KLaunch) (r p : Nat) :
    scores ℓ r (p+1) = scores ℓ r p ∪ {logWord ℓ r p} := by
  ext w
  simp only [scores,Set.mem_ofPred_eq,Set.mem_union,Set.mem_singleton_iff]
  constructor
  · rintro (h|⟨j,hj,rfl⟩)
    · exact .inl (.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact .inl (.inr ⟨_,h,rfl⟩)
      · exact .inr rfl
  · rintro ((h|⟨j,hj,rfl⟩)|h)
    · exact .inl h
    · exact .inr ⟨_,Nat.lt_succ_of_lt hj,rfl⟩
    · exact .inr ⟨p,Nat.lt_succ_self _,h⟩

private noncomputable def atCenter (ℓ : KLaunch) (r p m : Nat) (f : Nat → ℝ) : ℝ :=
  total ℓ r p f * (2:ℝ)^(-value f32 m)

private noncomputable def centeredWeight (ℓ : KLaunch) (r j m : Nat) : ℝ :=
  weight ℓ r j * (2:ℝ)^(-value f32 m)

private theorem atCenter_eq (ℓ : KLaunch) (r p m : Nat) (f : Nat → ℝ) :
    atCenter ℓ r p m f = ∑ j ∈ Finset.range p, centeredWeight ℓ r j m * f j := by
  unfold atCenter total centeredWeight
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun j _ => by ring)

private theorem center_unmasked {ℓ : KLaunch} {r j m : Nat} (h : logWord ℓ r j ≠ maskedWord) :
    centeredWeight ℓ r j m = (2:ℝ)^(value f32 (logWord ℓ r j)-value f32 m) := by
  rw [centeredWeight,weight,ite_eq_right h,← Real.rpow_add (by norm_num),sub_eq_add_neg]

private theorem zero_masked_center {ℓ : KLaunch} {r p : Nat}
    {f : Nat → ℝ} (h : Float.Maxima (scores ℓ r p) {maskedWord})
    (hf : ∀ j < p, logWord ℓ r j ≠ maskedWord → (f32.ex false (logWord ℓ r j)).fin = true) :
    atCenter ℓ r p maskedWord f = 0 := by
  rw [atCenter_eq]
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hm : logWord ℓ r j = maskedWord := by
    by_contra hn
    have hbad := (h _ rfl).2.2 _ (Or.inr ⟨j,hj',rfl⟩) (hf j hj' hn)
    exact Bool.false_ne_true hbad.1
  simp [centeredWeight,weight,hm]

private theorem centered_succ {ℓ : KLaunch} {r p m m' : Nat} {f : Nat → ℝ}
    (hm : Float.Maxima (scores ℓ r p) {m})
    (hf : ∀ j < p, logWord ℓ r j ≠ maskedWord → (f32.ex false (logWord ℓ r j)).fin = true)
    (hh : logWord ℓ r p ≠ maskedWord) :
    let α := if m = maskedWord then 0 else (2:ℝ)^(value f32 m-value f32 m')
    let ω := (2:ℝ)^(value f32 (logWord ℓ r p)-value f32 m')
    atCenter ℓ r (p+1) m' f = α * atCenter ℓ r p m f + ω*f p := by
  dsimp only
  have hs : atCenter ℓ r (p+1) m' f = atCenter ℓ r p m' f +
      centeredWeight ℓ r p m' * f p := by
    simp only [atCenter_eq,Finset.sum_range_succ]
  rw [hs,center_unmasked hh]
  congr 1
  by_cases hmask : m = maskedWord
  · subst m
    have hz : atCenter ℓ r p maskedWord f = 0 := zero_masked_center hm hf
    have ht : total ℓ r p f = 0 := by
      rcases mul_eq_zero.mp hz with h|h
      · exact h
      · exact False.elim ((Real.rpow_pos_of_pos (by norm_num) _).ne' h)
    simp [atCenter,ht]
  · rw [ite_eq_right hmask]
    unfold atCenter
    rw [← mul_assoc,mul_comm ((2:ℝ)^(value f32 m-value f32 m')) (total ℓ r p f),mul_assoc,
      ← Real.rpow_add (by norm_num),show value f32 m-value f32 m'+ -value f32 m = -value f32 m' by ring]

private theorem centered_skip {ℓ : KLaunch} {r p m : Nat} {f : Nat → ℝ}
    (h : logWord ℓ r p = maskedWord) :
    atCenter ℓ r (p+1) m f = atCenter ℓ r p m f := by
  simp [atCenter_eq,Finset.sum_range_succ,centeredWeight,weight,h]

private theorem center_nonneg (ℓ : KLaunch) (r j m : Nat) : 0 ≤ centeredWeight ℓ r j m :=
  mul_nonneg (weight_nonneg ..) (by positivity)

private theorem normalizer_range {ℓ : KLaunch} {r p m : Nat}
    (hm : Float.Maxima (scores ℓ r p) {m})
    (hf : ∀ j < p, logWord ℓ r j ≠ maskedWord → (f32.ex false (logWord ℓ r j)).fin = true) :
    0 ≤ atCenter ℓ r p m (fun _ => 1) ∧ atCenter ℓ r p m (fun _ => 1) ≤ p ∧
      (m ≠ maskedWord → 1 ≤ atCenter ℓ r p m (fun _ => 1)) := by
  rw [atCenter_eq]
  simp only [mul_one]
  have hN : ∀ j ∈ Finset.range p, 0 ≤ centeredWeight ℓ r j m := fun j _ => center_nonneg ..
  refine ⟨Finset.sum_nonneg hN,?_ ,?_⟩
  · have h : (p:ℝ) = ∑ _ ∈ Finset.range p, (1:ℝ) := by simp
    rw [h]
    apply Finset.sum_le_sum
    intro j hj
    by_cases hz : logWord ℓ r j = maskedWord
    · simp [centeredWeight,weight,hz]
    · have hb := (hm _ rfl).2.2 _ (Or.inr ⟨j,Finset.mem_range.mp hj,rfl⟩) (hf j (Finset.mem_range.mp hj) hz)
      rw [center_unmasked hz,← Real.rpow_zero (2:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_nonpos.mpr hb.2)
  · intro hn
    obtain ⟨j,hj,he⟩ := (hm _ rfl).2.1.resolve_left hn
    have hz : logWord ℓ r j ≠ maskedWord := he.symm ▸ hn
    have hw : centeredWeight ℓ r j m = 1 := by rw [center_unmasked hz,← he,sub_self,Real.rpow_zero]
    rw [← hw]
    exact Finset.single_le_sum hN (Finset.mem_range.mpr hj)

private theorem numerator_range {ℓ : KLaunch} {r e p m : Nat} {M : ℝ}
    (h : NumericInputs ℓ r e M) (hp : p ≤ pieceCount ℓ (headRow ℓ r)) :
    |atCenter ℓ r p m (fun j => value f32 (partialWord ℓ r j e))| ≤
      atCenter ℓ r p m (fun _ => 1)*M := by
  simp only [atCenter_eq,mul_one,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j hj => ?_))
  rw [abs_mul,abs_of_nonneg (center_nonneg ..)]
  by_cases hz : logWord ℓ r j = maskedWord
  · simp [centeredWeight,weight,hz]
  · exact mul_le_mul_of_nonneg_left (h.partialFinite _ ((Finset.mem_range.mp hj).trans_le hp) hz).2 (center_nonneg ..)

open Lachesis.Float in
private def single (o : Arith) : AluOp := .flt o f32 1 .rn false false

/-- The three words carried by one column through the piece loop. -/
structure MergeWords where
  center : Nat
  mass : Nat
  sum : Nat

private def Factor (x m a : Nat) : Prop :=
  ∃ z, (single .sub).gives [x,m] z ∧ Float.Holds .ex2 false [z] a

/-- The arithmetic of the first `p` pieces, in input order. The hardware
may choose any allowed approximation at each exponential. -/
inductive Prefix (ℓ : KLaunch) (r e : Nat) : Nat → MergeWords → Prop
  | start : Prefix ℓ r e 0 ⟨maskedWord,0,0⟩
  | skip {p q} : Prefix ℓ r e p q → logWord ℓ r p = maskedWord → Prefix ℓ r e (p+1) q
  | take {p q q' sc₁ wt₁ sc₂ wt₂ v} :
    Prefix ℓ r e p q → logWord ℓ r p ≠ maskedWord →
    (single (.pick true false 2)).gives [q.center,logWord ℓ r p] q'.center →
    Factor q.center q'.center sc₁ → Factor (logWord ℓ r p) q'.center wt₁ →
    (single .fma).gives [q.mass,sc₁,wt₁] q'.mass →
    Factor q.center q'.center sc₂ → Factor (logWord ℓ r p) q'.center wt₂ →
    (single .mul).gives [wt₂,partialWord ℓ r p e] v →
    (single .fma).gives [q.sum,sc₂,v] q'.sum → Prefix ℓ r e (p+1) q'

private noncomputable def massAt (ℓ : KLaunch) (r p m : Nat) : ℝ := atCenter ℓ r p m (fun _ => 1)
private noncomputable def sumAt (ℓ : KLaunch) (r e p m : Nat) : ℝ :=
  atCenter ℓ r p m (fun j => value f32 (partialWord ℓ r j e))

private theorem small_mass {p : Nat} {L γ l : ℝ} (hp : p ≤ 4096) (hL : 0 ≤ L)
    (hLp : L ≤ p) (hγ : γ ≤ 1/31) (hl : |l-L| ≤ γ*L) : |l| ≤ 2^30 := by
  have hγ' := mul_le_mul_of_nonneg_right hγ hL
  have hLp' : (p:ℝ) ≤ 4096 := by exact_mod_cast hp
  linarith [(abs_sub_abs_le_abs_sub l L).trans hl,abs_of_nonneg hL]

private theorem small_sum {p : Nat} {L M A γ a : ℝ} (hp : p ≤ 4096) (hL : 0 ≤ L)
    (hLp : L ≤ p) (hM : 0 ≤ M ∧ M ≤ 2^15) (hγ : γ ≤ 1/31) (hA : |A| ≤ L*M)
    (ha : |a-A| ≤ γ*L*M) : |a| ≤ 2^30 := by
  have hLp' : (p:ℝ) ≤ 4096 := by exact_mod_cast hp
  have hprod := mul_le_mul (hLp.trans hLp') hM.2 hM.1 (by norm_num : (0:ℝ) ≤ 4096)
  have hγ' := mul_le_mul_of_nonneg_right hγ (mul_nonneg hL hM.1)
  linarith [(abs_sub_abs_le_abs_sub a A).trans ha]

private theorem comparison_weight {ℓ : KLaunch} {r e p j m : Nat} {M : ℝ} (h : NumericInputs ℓ r e M)
    (hp : p ≤ pieceCount ℓ (headRow ℓ r)) (hm : Float.Maxima (scores ℓ r p) {m})
    (hj : j < p) (hz : logWord ℓ r j ≠ maskedWord) (hn : m ≠ maskedWord) :
    -(32:ℝ) ≤ value f32 (logWord ℓ r j)-value f32 m ∧
      value f32 (logWord ℓ r j)-value f32 m ≤ 0 := by
  have hf := h.logFinite j (hj.trans_le hp) hz
  have hle := ((hm _ rfl).2.2 _ (Or.inr ⟨j,hj,rfl⟩) hf).2
  obtain ⟨k,hk,he⟩ := (hm _ rfl).2.1.resolve_left hn
  have hy := h.spread j (hj.trans_le hp) hz k (hk.trans_le hp) (he ▸ hn)
  rw [← he] at hy
  exact ⟨(abs_le.mp hy).1,sub_nonpos.mpr hle⟩

private theorem factor_ok {x m a : Nat} (h : Factor x m a)
    (hf : (f32.ex false x).fin = true) (hm : (f32.ex false m).fin = true)
    (hd : -(32:ℝ) ≤ value f32 x-value f32 m ∧ value f32 x-value f32 m ≤ 0) :
    let w := (2:ℝ)^(value f32 x-value f32 m)
    1/2^32 ≤ w ∧ w ≤ 1 ∧ (f32.ex false a).fin = true ∧
      |value f32 a-w| ≤ 17*unit32*w := by
  obtain ⟨z,hs,he⟩ := h
  obtain ⟨hf',hw⟩ := weight_error hf hm hs he hd.1 hd.2
  refine ⟨?_,?_,hf',?_⟩
  · simpa [value] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd.1
  · simpa [value] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hd.2
  · simpa [unit32,value,div_eq_mul_inv] using hw

private theorem factor_rescale {ℓ : KLaunch} {r e p m m' a : Nat} {M : ℝ} (h : NumericInputs ℓ r e M)
    (hp : p+1 ≤ pieceCount ℓ (headRow ℓ r)) (hm : Float.Maxima (scores ℓ r p) {m})
    (hm' : Float.Maxima (scores ℓ r (p+1)) {m'}) (hf' : (f32.ex false m').fin = true)
    (hnot : m' ≠ maskedWord) (he : Factor m m' a) :
    let α := if m = maskedWord then 0 else (2:ℝ)^(value f32 m-value f32 m')
    0 ≤ α ∧ α ≤ 1 ∧ (f32.ex false a).fin = true ∧ |value f32 a-α| ≤ 17*unit32*α := by
  dsimp only
  by_cases hmask : m = maskedWord
  · subst m
    obtain ⟨z,hz,he⟩ := he
    have ha := first_rescale hf' hz he
    subst a
    have hz' : f32.ex false 0 = .num false 0 1 (-149) := rfl
    simp [value,hz',Float.Ex.fin,Float.Ex.toRat]
  · obtain ⟨j,hj,hmj⟩ := (hm _ rfl).2.1.resolve_left hmask
    have hnm : logWord ℓ r j ≠ maskedWord := hmj ▸ hmask
    have hg := comparison_weight h hp hm' (Nat.lt_succ_of_lt hj) hnm hnot
    rw [← hmj] at hg
    obtain ⟨ha₀,ha₁,haf,herr⟩ := factor_ok he (by rw [hmj]; exact h.logFinite j (hj.trans_le (Nat.le_of_succ_le hp)) hnm) hf' hg
    rw [ite_eq_right hmask]
    exact ⟨by linarith,ha₁,haf,herr⟩

private theorem γ_succ (p : Nat) :
    accumulationError (p+1) = (1+20*unit32)*(1+accumulationError p)-1 := by
  unfold accumulationError
  rw [pow_succ]
  ring

/-- The f32 loop words stay within a forward-error budget relative to
the exact sum of the centered weights. The bound for the numerator uses
the same weight sum and the partials' magnitude. -/
theorem prefix_error {ℓ : KLaunch} {d : KDecoded} {sh : Shape} {r e p : Nat} {M : ℝ} {q : MergeWords}
    (hc : Contract ℓ d sh) (hr : splitRow ℓ r) (h : NumericInputs ℓ r e M) (hp : p ≤ pieceCount ℓ (headRow ℓ r))
    (run : Prefix ℓ r e p q) :
    let L := massAt ℓ r p q.center
    let A := sumAt ℓ r e p q.center
    Float.Maxima (scores ℓ r p) {q.center} ∧
      (f32.ex false q.mass).fin = true ∧ (f32.ex false q.sum).fin = true ∧
      |value f32 q.mass-L| ≤ accumulationError p*L ∧
      |value f32 q.sum-A| ≤ accumulationError p*L*max M (1/2^80) := by
  induction run with
  | start =>
    have hs : scores ℓ r 0 = {maskedWord} := by ext w; simp [scores]
    have hmax : Float.Maxima {maskedWord} {maskedWord} := Float.MaxInput.single ⟨by decide,.inr rfl⟩
    have hz : f32.ex false 0 = .num false 0 1 (-149) := rfl
    simp [hs,hmax,hz,Float.Ex.fin,value,Float.Ex.toRat,massAt,sumAt,atCenter,total,accumulationError]
  | @skip p q _ hmask ih =>
    obtain ⟨hm,hfl,hfa,hl,ha⟩ := ih (Nat.le_of_succ_le hp)
    have hz : scores ℓ r (p+1) = scores ℓ r p := by
      rw [scores_succ,hmask]
      exact Set.union_eq_left.mpr (by intro w hw; exact Or.inl hw)
    let L := massAt ℓ r p q.center
    have hh (f : Nat → ℝ) := centered_skip (m := q.center) (f := f) hmask
    have hL : 0 ≤ L := (normalizer_range hm (fun j hj => h.logFinite j (hj.trans_le (Nat.le_of_succ_le hp)))).1
    have hγ := accumulation_budget (Nat.le_of_succ_le (hp.trans h.count))
    have hle : accumulationError p ≤ accumulationError (p+1) := by
      rw [γ_succ]
      have ht := mul_nonneg (show 0 ≤ 20*unit32 by norm_num [unit32]) (by linarith [hγ.1] : 0 ≤ 1+accumulationError p)
      linarith
    have ht := mul_le_mul_of_nonneg_right hle hL
    have hmag : 0 ≤ max M (1/2^80) := h.magnitude.1.trans (le_max_left ..)
    exact ⟨hz.symm ▸ hm,hfl,hfa,by simpa only [L,massAt,hh] using hl.trans ht,
      by simpa only [L,massAt,sumAt,hh] using ha.trans (mul_le_mul_of_nonneg_right ht hmag)⟩
  | @take p q q' sc₁ wt₁ sc₂ wt₂ v _ hmask hm' hs₁ hw₁ hml hs₂ hw₂ hv hma ih =>
    have hp₀ := Nat.le_of_succ_le hp
    obtain ⟨hm,hfl,hfa,hl,ha⟩ := ih hp₀
    let y := logWord ℓ r p
    have hy := h.logFinite p (Nat.lt_of_succ_le hp) hmask
    have hyWidth := ((hc.piecesWritten r hr p (Nat.lt_of_succ_le hp)).1).width
    have hnew := Float.Maxima.two hm (Float.MaxInput.single (x := y) ⟨hyWidth,.inl hy⟩)
    have hnew' : Float.Maxima (scores ℓ r (p+1)) {q'.center} := by
      rw [scores_succ]
      rintro w rfl
      exact hnew _ ⟨[q.center,y],.cons rfl (.cons rfl .nil),hm'⟩
    have hfin := ((hnew' _ rfl).2.2 y (.inr ⟨p,Nat.lt_succ_self _,rfl⟩) hy).1
    have hn : q'.center ≠ maskedWord := by intro e; rw [e] at hfin; exact Bool.false_ne_true hfin
    have hΔ := comparison_weight h hp hnew' (Nat.lt_succ_self p) hmask hn
    obtain ⟨hω₀,hω₁,hwt₁,hwe₁⟩ := factor_ok hw₁ hy hfin hΔ
    obtain ⟨_,_,hwt₂,hwe₂⟩ := factor_ok hw₂ hy hfin hΔ
    obtain ⟨hα₀,hα₁,hsc₁,hse₁⟩ := factor_rescale h hp hm hnew' hfin hn hs₁
    obtain ⟨_,_,hsc₂,hse₂⟩ := factor_rescale h hp hm hnew' hfin hn hs₂
    let M' := max M (1/2^80)
    have hM' : M' ≤ 2^15 := max_le h.magnitude.2 (by norm_num)
    have hM'₀ : 0 ≤ M' := h.magnitude.1.trans (le_max_left ..)
    have hMlow : (1:ℝ)/2^80 ≤ M' := le_max_right ..
    have hL := normalizer_range hm (fun j hj => h.logFinite _ (hj.trans_le hp₀))
    have hA := (numerator_range (m := q.center) h hp₀).trans
      (mul_le_mul_of_nonneg_left (le_max_left M (1/2^80)) hL.1)
    have hγ := accumulation_budget (hp₀.trans h.count)
    have hlcap := small_mass (hp₀.trans h.count) hL.1 hL.2.1 hγ.2 hl
    have hacap := small_sum (hp₀.trans h.count) hL.1 hL.2.1 ⟨hM'₀,hM'⟩ hγ.2 hA ha
    obtain ⟨hxf,hx⟩ := h.partialFinite _ (Nat.lt_of_succ_le hp) hmask
    obtain ⟨hl',hd⟩ := denominator_step hfl hsc₁ hwt₁ hml hα₀ hα₁ hω₀ hω₁ hlcap hse₁ hwe₁
    obtain ⟨ha',hs⟩ := accumulator_step hfa hsc₂ hwt₂ hxf hv hma hα₀ hα₁ hω₀ hω₁
      hMlow (hM'.trans (by norm_num)) hacap (hx.trans (le_max_left ..)) hse₂ hwe₂
    have upd (f : Nat → ℝ) := centered_succ (m' := q'.center) (f := f) hm (fun j hj => h.logFinite _ (hj.trans_le hp₀)) hmask
    let L := atCenter ℓ r p q.center (fun _ => 1)
    have hL₀ : 0 ≤ L := hL.1
    have hω := (show 0 ≤ (1:ℝ)/2^32 by positivity).trans hω₀
    dsimp only [massAt,sumAt] at *
    refine ⟨hnew',hl',ha',?_,?_⟩
    · rw [upd (fun _ => 1),γ_succ]
      have hLa : |L| ≤ L*1 := by rw [abs_of_nonneg hL₀,mul_one]
      have he := accumulate_bound (M := 1) (v := 1) (z := value f32 q'.mass)
        (δ := 20*unit32) (by norm_num) hα₀ hω hγ.1 (by norm_num [unit32]) hLa
        (by simpa only [mul_one,L] using hl) (by simpa only [mul_one,value,unit32] using hd)
      simpa only [mul_one,L] using he
    · rw [upd (fun j => value f32 (partialWord ℓ r j e)),upd (fun _ => 1),γ_succ]
      simpa only [mul_one,value,unit32] using accumulate_bound hM'₀ hα₀ hω hγ.1
        (by norm_num [unit32]) hA ha hs


private theorem center_reference {ℓ : KLaunch} {r e m : Nat} :
    exactMerge ℓ r e = sumAt ℓ r e (pieceCount ℓ (headRow ℓ r)) m /
      massAt ℓ r (pieceCount ℓ (headRow ℓ r)) m := by
  unfold exactMerge sumAt massAt atCenter
  exact (mul_div_mul_right _ _ (Real.rpow_pos_of_pos (by norm_num) _).ne').symm

private theorem normalization_budget {n : Nat} (h : n ≤ 4096) :
    0 ≤ normalizationError n ∧ normalizationError n ≤ 1/15 := by
  have hg := accumulation_budget h
  have hden : 0 < 1-accumulationError n := by linarith [hg.2]
  unfold normalizationError
  exact ⟨div_nonneg (by linarith [hg.1]) hden.le, (div_le_iff₀ hden).mpr (by linarith [hg.2])⟩

private theorem eps_nonneg {n : Nat} (h : n ≤ 4096) : 0 ≤ epsO n := by
  have hn := (normalization_budget h).1
  have h₁ : (1:ℝ) ≤ 1+normalizationError n := by linarith
  have h₂ : (1:ℝ) ≤ (1+unit32)^2 := by norm_num [unit32]
  have h₃ : (1:ℝ) ≤ 1+unitBF := by norm_num [unitBF]
  unfold epsO
  have h := mul_le_mul (mul_le_mul h₁ h₂ zero_le_one (by linarith)) h₃ (by positivity) (by positivity)
  linarith

/-- The numerical budget for the entire scalar recurrence and epilogue.
Each instruction uses the model's value relation, including the
division spelling used by `rcp.rn` and the selected BF16 half. -/
theorem merge_word_error {ℓ : KLaunch} {d : KDecoded} {sh : Shape} {r e : Nat} {M : ℝ}
    {q : MergeWords} {inv mul : Nat} (hc : Contract ℓ d sh) (hr : splitRow ℓ r)
    (h : NumericInputs ℓ r e M) (run : Prefix ℓ r e (pieceCount ℓ (headRow ℓ r)) q)
    (hzero : q.center = maskedWord → inv = 0)
    (hinv : q.center ≠ maskedWord → (single .div).gives [0x3f800000,q.mass] inv)
    (hmul : (single .mul).gives [q.sum,inv] mul) :
    ∃ out, bf16.round .rn false false (f32.ex false mul) = some out ∧
      (bf16.ex false out).fin = true ∧
      |value bf16 out-exactMerge ℓ r e| ≤ epsO (pieceCount ℓ (headRow ℓ r))*max M (1/2^80)+floorO := by
  let p := pieceCount ℓ (headRow ℓ r)
  let L := massAt ℓ r p q.center
  let A := sumAt ℓ r e p q.center
  let γ := accumulationError p
  let M' := max M (1/2^80)
  have hp : p ≤ 4096 := h.count
  have hM' : M' ≤ 2^15 := max_le h.magnitude.2 (by norm_num)
  have hM'₀ : 0 ≤ M' := h.magnitude.1.trans (le_max_left ..)
  obtain ⟨hm,hfl,hfa,hl,ha⟩ := prefix_error hc hr h (Nat.le_refl p) run
  have hL := normalizer_range hm (fun j hj => h.logFinite _ hj)
  have hA := (numerator_range (m := q.center) h (Nat.le_refl p)).trans
    (mul_le_mul_of_nonneg_left (le_max_left M (1/2^80)) hL.1)
  have hγ := accumulation_budget hp
  change |value f32 q.mass-L| ≤ γ*L at hl
  change |value f32 q.sum-A| ≤ γ*L*M' at ha
  change |A| ≤ L*M' at hA
  rw [center_reference (m := q.center)]
  change ∃ out, bf16.round .rn false false (f32.ex false mul) = some out ∧
    (bf16.ex false out).fin = true ∧ |value bf16 out-A/L| ≤ epsO p*M'+floorO
  by_cases hmask : q.center = maskedWord
  · have hLz : L = 0 := by
      dsimp only [L,massAt]
      rw [hmask]
      exact zero_masked_center (hmask ▸ hm) (fun j hj => h.logFinite _ hj)
    rw [hLz,div_zero]
    have he := hzero hmask
    have hin : f32.ex false inv = .num false 0 1 (-149) := by rw [he]; rfl
    have hin' : value f32 inv = 0 := by rw [value,hin]; simp [Float.Ex.toRat]
    have hmulZero : |value f32 q.sum * value f32 inv| ≤ 2^120 := by
      rw [hin',mul_zero,abs_zero]
      positivity
    obtain ⟨hf,hm',_⟩ := f32_mul hmul hfa (by rw [hin]; rfl) hmulZero
    change |value f32 mul - value f32 q.sum * value f32 inv| ≤
      max (|value f32 q.sum * value f32 inv| / 2^24) (1/2^150) at hm'
    have hm'' : |value f32 mul| ≤ 1/2^150 := by
      simpa only [hin',mul_zero,sub_zero,abs_zero,zero_div,max_eq_right (show (0:ℝ) ≤ 1/2^150 by positivity)] using hm'
    obtain ⟨out,hw,hbw,herr⟩ := bfloat_round hf (hm''.trans (by norm_num))
    have hh : |value bf16 out| ≤ floorO := by
      have htt : |value bf16 out-value f32 mul| ≤ unitBF * |value f32 mul|+1/2^134 :=
        herr.trans (max_le
          (by change |value f32 mul| / 2^8 ≤ unitBF * |value f32 mul| + 1/2^134
              rw [show |value f32 mul| / 2^8 = unitBF * |value f32 mul| by unfold unitBF; ring]
              exact le_add_of_nonneg_right (by positivity))
          (le_add_of_nonneg_left (mul_nonneg (by norm_num [unitBF]) (abs_nonneg _))))
      have h := mul_le_mul_of_nonneg_left hm'' (by norm_num [unitBF] : 0 ≤ unitBF)
      unfold floorO
      linarith [(abs_sub_abs_le_abs_sub (value bf16 out) (value f32 mul)).trans htt]
    exact ⟨out,hw,hbw,by rw [sub_zero]; exact hh.trans (le_add_of_nonneg_left (mul_nonneg (eps_nonneg hp) hM'₀))⟩
  · have hlo : 1 ≤ L := hL.2.2 hmask
    have hγ₁ : γ ≤ 1/31 := hγ.2
    have hprod := mul_le_mul_of_nonneg_right hγ₁ (show 0 ≤ L from hL.1)
    have hupper : L ≤ 4096 := hL.2.1.trans (by exact_mod_cast hp)
    have hl₀ : 1/2 ≤ value f32 q.mass := by linarith [(abs_le.mp hl).1]
    have hl₁ : value f32 q.mass ≤ 2^16 := by linarith [(abs_le.mp hl).2]
    have hlp : 0 < value f32 q.mass := by linarith
    obtain ⟨hfin,hin⟩ := reciprocal_error hfl hl₀ hl₁ (hinv hmask)
    obtain ⟨_,hnorm⟩ := normalization_bound (by linarith : 0 < L) hM'₀ (by linarith) ha hl hA
    have href : |A/L| ≤ M' := by rw [abs_div,abs_of_pos (by linarith : 0 < L),div_le_iff₀ (by linarith : 0 < L)]; linarith
    have hquot : |value f32 q.sum/value f32 q.mass| ≤ 2^16 := by
      have hnorm' : |value f32 q.sum/value f32 q.mass-A/L| ≤ normalizationError p*M' := hnorm
      have h := (abs_sub_abs_le_abs_sub _ _).trans hnorm'
      have hδ := mul_le_mul_of_nonneg_right (normalization_budget hp).2 hM'₀
      linarith only [h,href,hδ,hM']
    have hivi : |value f32 inv| ≤ (1+unit32)/value f32 q.mass := by
      have hn : 0 < 1/value f32 q.mass := div_pos zero_lt_one hlp
      have hin' : |value f32 inv-1/value f32 q.mass| ≤ unit32/value f32 q.mass := hin
      have he := (abs_sub_abs_le_abs_sub _ _).trans hin'
      rw [abs_of_pos hn] at he
      rw [add_div]
      linarith
    have hprod : |value f32 q.sum * value f32 inv| ≤ 2^17 := by
      calc
        _ ≤ |value f32 q.sum| *((1+unit32)/value f32 q.mass) := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hivi (abs_nonneg _)
        _ = (1+unit32) * |value f32 q.sum/value f32 q.mass| := by
          rw [abs_div,abs_of_pos hlp]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hquot (by norm_num [unit32])).trans (by norm_num [unit32])
    obtain ⟨hfm,he,_⟩ := f32_mul hmul hfa hfin (hprod.trans (by norm_num))
    have he' : |value f32 mul-value f32 q.sum*value f32 inv| ≤ unit32 * |value f32 q.sum*value f32 inv|+1/2^150 := by
      refine he.trans (max_le ?_ ?_)
      · change |value f32 q.sum * value f32 inv| / 2^24 ≤
          unit32 * |value f32 q.sum * value f32 inv| + 1/2^150
        rw [show |value f32 q.sum * value f32 inv| / 2^24 =
          unit32 * |value f32 q.sum * value f32 inv| by unfold unit32; ring]
        exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by unfold unit32; positivity)
    have hmulcap : |value f32 mul| ≤ 2^20 := by
      have h := (abs_sub_abs_le_abs_sub _ _).trans he'
      have h' := mul_le_mul_of_nonneg_left hprod (by norm_num [unit32] : 0 ≤ unit32)
      unfold unit32 at h h'
      linarith only [h,h',hprod]
    obtain ⟨out,hw,hfb,herr⟩ := bfloat_round hfm hmulcap
    refine ⟨out,hw,hfb,epilogue_bound hp (by linarith) hM'₀ hA ha hl hin he' ?_⟩
    refine herr.trans (max_le ?_ ?_)
    · change |value f32 mul| / 2^8 ≤ unitBF * |value f32 mul| + 1/2^134
      rw [show |value f32 mul| / 2^8 = unitBF * |value f32 mul| by unfold unitBF; ring]
      exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by unfold unitBF; positivity)

/-- The final mass is positive exactly when the row has a contributing
piece. This decides the epilogue's reciprocal selection. -/
theorem mass_positive {ℓ : KLaunch} {d : KDecoded} {sh : Shape} {r e : Nat} {M : ℝ} {q : MergeWords}
    (hc : Contract ℓ d sh) (hr : splitRow ℓ r) (h : NumericInputs ℓ r e M)
    (run : Prefix ℓ r e (pieceCount ℓ (headRow ℓ r)) q) :
    (f32.ex false q.mass).fin = true ∧ (0 < value f32 q.mass ↔ q.center ≠ maskedWord) := by
  let n := pieceCount ℓ (headRow ℓ r)
  let L := massAt ℓ r n q.center
  obtain ⟨hm,hf,_,hl,_⟩ := prefix_error hc hr h (Nat.le_refl n) run
  change |value f32 q.mass-L| ≤ accumulationError n*L at hl
  have hL := normalizer_range hm (fun _ hj => h.logFinite _ hj)
  refine ⟨hf,?_⟩
  constructor
  · intro hp he
    have hz : L = 0 := by
      dsimp only [L,massAt]
      rw [he]
      exact zero_masked_center (he ▸ hm) (fun _ hj => h.logFinite _ hj)
    rw [hz,mul_zero,sub_zero] at hl
    exact (not_lt_of_ge (abs_nonpos_iff.mp hl).le) hp
  · intro hm'
    have h₀ : 1 ≤ L := hL.2.2 hm'
    have h₁ := mul_le_mul_of_nonneg_right (accumulation_budget h.count).2 (show 0 ≤ L from hL.1)
    linarith [(abs_le.mp hl).1]

#print axioms merge_word_error

#print axioms exactMerge_abs
#print axioms normalization_bound
#print axioms accumulation_budget
#print axioms accumulate_bound
#print axioms epilogue_bound
#print axioms prefix_error

end Lachesis.SealKV
