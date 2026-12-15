import Proofs.SealKV.Weights

/-! Local rounding in the merge's f32 weighted updates and final reciprocal. -/

namespace Lachesis.SealKV

open Lachesis.Float

local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)
local notation "fin[" x "]" => (Eq (Ex.fin (Fmt.ex f32 false x)) true)
local notation "u" => (1 / (2:ℝ)^24)

private theorem incoming_error {w x p : Nat} {ω M : ℝ}
    (hw : fin[w]) (hx : fin[x]) (hg : (AluOp.flt .mul f32 1 .rn false false).gives [w,x] p)
    (hweight : |v[w]-ω| ≤ 17*u*ω) (hω : 1/2^32 ≤ ω) (hw₁ : ω ≤ 1)
    (hM : 1/2^80 ≤ M) (hM' : M ≤ 2^30) (hx' : |v[x]| ≤ M) :
    fin[p] ∧ |v[p]-ω*v[x]| ≤ 18.01*u*ω*M := by
  have hωp : 0 ≤ ω := by linarith
  have hMp : 0 ≤ M := by linarith
  have hwv : |v[w]| ≤ (1+17*u)*ω := by
    linarith [(abs_sub_abs_le_abs_sub v[w] ω).trans hweight,abs_of_nonneg hωp]
  have hprod : |v[w]*v[x]| ≤ (1+17*u)*(ω*M) := by
    rw [abs_mul]
    exact (mul_le_mul hwv hx' (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbound : |v[w]*v[x]| ≤ 2^120 := by
    have h : ω*M ≤ 2^30 := (mul_le_mul_of_nonneg_right hw₁ hMp).trans (by simpa using hM')
    exact hprod.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans (by norm_num))
  obtain ⟨hp,hr,_⟩ := f32_mul hg hw hx hbound
  have hfloor : 1/(2:ℝ)^150 ≤ 1.01*u*(ω*M) := by
    have h := mul_le_mul hω hM (by norm_num : (0:ℝ) ≤ 1/2^80) hωp
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1.01*u)
    exact le_trans (by norm_num) h'
  have hm : |v[p]-v[w]*v[x]| ≤ 1.01*u*(ω*M) := hr.trans (max_le
    (by rw [div_eq_mul_inv]; have h := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ ((2:ℝ)^24)⁻¹)
        nlinarith only [h,mul_nonneg hωp hMp]) hfloor)
  have hv : |v[w]*v[x]-ω*v[x]| ≤ 17*u*ω*M := by
    rw [← sub_mul,abs_mul]
    exact mul_le_mul hweight hx' (abs_nonneg _) (by positivity)
  exact ⟨hp,(abs_sub_le _ (v[w]*v[x]) _).trans (by linarith)⟩

private theorem fused_update {a sc p z : Nat} {α ω y M : ℝ}
    (ha : fin[a]) (hsc : fin[sc]) (hp : fin[p])
    (hg : (AluOp.flt .fma f32 1 .rn false false).gives [a,sc,p] z)
    (hα : 0 ≤ α) (ha₁ : α ≤ 1)
    (hω : 1/2^32 ≤ ω) (hw₁ : ω ≤ 1) (hM : 1/2^80 ≤ M) (hM' : M ≤ 2^30)
    (hacc : |v[a]| ≤ 2^30) (hy : |y| ≤ M)
    (hscale : |v[sc]-α| ≤ 17*u*α) (hin : |v[p]-ω*y| ≤ 18.01*u*ω*M) :
    fin[z] ∧ |v[z]-(α*v[a]+ω*y)| ≤ 20*u*(α*|v[a]|+ω*M) := by
  let S := α*|v[a]|+ω*M
  have hωp : 0 ≤ ω := by linarith
  have hMp : 0 ≤ M := by linarith
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hS' : S ≤ 2^31 := by
    have h₁ := (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg v[a])).trans (by simpa using hacc)
    have h₂ := (mul_le_mul_of_nonneg_right hw₁ hMp).trans (by simpa using hM')
    dsimp [S]
    linarith
  have hprev : |v[a]*v[sc] - α*v[a]| ≤ 17*u*(α*|v[a]|) := by
    rw [show v[a]*v[sc]-α*v[a] = (v[sc]-α)*v[a] by ring,abs_mul]
    exact (mul_le_mul_of_nonneg_right hscale (abs_nonneg _)).trans_eq (by ring)
  have hterm : |v[a]*v[sc]+v[p] - (α*v[a]+ω*y)| ≤ 18.01*u*S := by
    rw [show v[a]*v[sc]+v[p]-(α*v[a]+ω*y) = (v[a]*v[sc]-α*v[a])+(v[p]-ω*y) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hprev hin).trans ?_)
    have hn : 0 ≤ α*|v[a]| := by positivity
    dsimp [S]
    linarith only [hn]
  have hexact : |α*v[a]+ω*y| ≤ S := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hα,abs_of_nonneg hωp]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hy hωp) _
  have hcalc : |v[a]*v[sc]+v[p]| ≤ (1+18.01*u)*S := by
    have le := (abs_sub_abs_le_abs_sub (v[a]*v[sc]+v[p]) (α*v[a]+ω*y)).trans hterm
    linarith only [le,hexact,hS]
  have hbound := hcalc.trans (mul_le_mul_of_nonneg_right (by norm_num : 1+18.01*u ≤ 2) hS)
  obtain ⟨hz,hr⟩ := f32_fma hg ha hsc hp (hbound.trans (by linarith))
  have hfloor : 1/(2:ℝ)^150 ≤ 1.01*u*S := by
    have hm := mul_le_mul hω hM (by norm_num : (0:ℝ) ≤ 1/2^80) hωp
    have hSlo : ω*M ≤ S := le_add_of_nonneg_left (by positivity)
    have h := mul_le_mul_of_nonneg_left (hm.trans hSlo) (by positivity : 0 ≤ 1.01*u)
    exact le_trans (by norm_num) h
  have hround : |v[z]-(v[a]*v[sc]+v[p])| ≤ 1.01*u*S := hr.trans (max_le
    (by have hm := div_le_div_of_nonneg_right hcalc (by positivity : 0 ≤ (2:ℝ)^24)
        linarith only [hm,hS]) hfloor)
  exact ⟨hz,(abs_sub_le _ (v[a]*v[sc]+v[p]) _).trans (by linarith only [hround,hterm,hS])⟩

/-- The rounded weighted incoming value followed by the fused accumulator
update. This bound includes both weight errors. -/
theorem accumulator_step {a sc w x p z : Nat} {α ω M : ℝ}
    (ha : fin[a]) (hs : fin[sc]) (hw : fin[w]) (hx : fin[x])
    (hg : (AluOp.flt .mul f32 1 .rn false false).gives [w,x] p)
    (hf : (AluOp.flt .fma f32 1 .rn false false).gives [a,sc,p] z)
    (hα : 0 ≤ α) (ha₁ : α ≤ 1) (hω : 1/2^32 ≤ ω) (hw₁ : ω ≤ 1)
    (hM : 1/2^80 ≤ M) (hM' : M ≤ 2^30) (hacc : |v[a]| ≤ 2^30) (hv : |v[x]| ≤ M)
    (hscale : |v[sc]-α| ≤ 17*u*α) (hweight : |v[w]-ω| ≤ 17*u*ω) :
    fin[z] ∧ |v[z]-(α*v[a]+ω*v[x])| ≤ 20*u*(α*|v[a]|+ω*M) := by
  obtain ⟨hp,he⟩ := incoming_error hw hx hg hweight hω hw₁ hM hM' hv
  exact fused_update ha hs hp hf hα ha₁ hω hw₁ hM hM' hacc hv hscale he

/-- The denominator uses one fused update and no incoming value product. -/
theorem denominator_step {l sc w z : Nat} {α ω : ℝ}
    (hl : fin[l]) (hs : fin[sc]) (hw : fin[w])
    (hf : (AluOp.flt .fma f32 1 .rn false false).gives [l,sc,w] z)
    (hα : 0 ≤ α) (ha₁ : α ≤ 1) (hω : 1/2^32 ≤ ω) (hw₁ : ω ≤ 1) (hacc : |v[l]| ≤ 2^30)
    (hscale : |v[sc]-α| ≤ 17*u*α) (hweight : |v[w]-ω| ≤ 17*u*ω) :
    fin[z] ∧ |v[z]-(α*v[l]+ω)| ≤ 20*u*(α*|v[l]|+ω) := by
  have hin : |v[w]-ω*1| ≤ 18.01*u*ω*1 := by
    rw [mul_one,mul_one]
    exact hweight.trans (by linarith : 17*u*ω ≤ 18.01*u*ω)
  simpa only [mul_one] using fused_update hl hs hw hf hα ha₁ hω hw₁
    (by norm_num : (1:ℝ)/2^80 ≤ 1) (by norm_num) hacc (by norm_num : |(1:ℝ)| ≤ 1) hscale hin

set_option maxRecDepth 4096 in
/-- `rcp.rn.f32` lowers to correctly rounded division with numerator
one. For the merge's positive denominator its reciprocal is normal. -/
theorem reciprocal_error {l r : Nat} (hl : fin[l]) (hlo : 1/2 ≤ v[l]) (hhi : v[l] ≤ 2^16)
    (hr : (AluOp.flt .div f32 1 .rn false false).gives [0x3f800000,l] r) :
    fin[r] ∧ |v[r]-1/v[l]| ≤ u/v[l] := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hl
  let s := (f32.model l).signBit
  let n := t.sig.natAbs
  let q := t.exp-t.frac
  have hd : f32.ex false l = .num s n 1 q := by rw [Fmt.ex,ht]; rfl
  have hs : s = false := by
    rw [hd,num_value] at hlo
    cases hs : s
    · rfl
    · rw [hs,ite_eq_left rfl,neg_one_mul] at hlo
      have hn : (0:ℝ) ≤ (n:ℝ)/1*2^q := by positivity
      linarith
  have hn : 0 < n := by
    by_contra! he
    rw [hd,hs,show n = 0 by omega] at hlo
    norm_num [Ex.toRat] at hlo
  have hon : f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) := rfl
  let exactRcp := Ex.num false (2^23) n (-23-q)
  have hval : (exactRcp.toRat : ℝ) = 1/v[l] := by
    rw [hd,hs,num_value]
    simp only [num_value,Bool.false_eq_true,ite_false,one_mul,Nat.cast_one,div_one,Nat.cast_pow,Nat.cast_ofNat]
    rw [zpow_sub₀ two_ne_zero,zpow_neg,zpow_ofNat]
    have hzn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hp : (2:ℝ)^q ≠ 0 := by positivity
    field_simp
  have hpos : 0 < v[l] := by linarith
  have huv : 1/v[l] ≤ 2 := by rw [div_le_iff₀ hpos]; linarith
  have hlow : 1/(2:ℝ)^16 ≤ 1/v[l] := one_div_le_one_div_of_le hpos hhi
  have hbound : |(exactRcp.toRat : ℝ)| ≤ 2^127 := by rw [hval,abs_of_pos (by positivity)]; linarith
  obtain ⟨w,hw,hfin,herr,_⟩ := f32_nearest false hn hbound
  have he : r = w := by
    refine f32_scalar hr ?_
    rw [List.map_cons,List.map_cons,List.map_nil,hon,hd,hs]
    change f32.round .rn false false (Ex.div (.num false (2^23) 1 (-23)) (.num false n 1 q)) = some w
    simpa [Ex.div,hn.ne',exactRcp] using hw
  rw [he]
  refine ⟨hfin,?_⟩
  have hpos' : 0 < 1/v[l] := div_pos zero_lt_one hpos
  rw [hval,abs_of_pos hpos'] at herr
  refine herr.trans (max_le (le_of_eq (by ring)) ?_)
  have h : (1:ℝ)/2^150 ≤ u*(1/2^16) := by norm_num
  exact (h.trans (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ u))).trans_eq (by ring)

#print axioms accumulator_step
#print axioms denominator_step
#print axioms reciprocal_error

end Lachesis.SealKV
