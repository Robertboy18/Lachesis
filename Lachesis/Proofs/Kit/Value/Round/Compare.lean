import Proofs.Kit.Value.Round.Arithmetic
import Proofs.Kit.Value.Splice.Fields

/-!
# Real order and exact sign changes at finite words

The comparison in Ex uses the integer numerators at a common exponent.
The same positive power of two relates both to their real values, also
when either operand is a signed zero.
-/

namespace Lachesis.Float

local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

variable {x y w : Nat}

theorem f32_zero : v[0] = 0 := by
  rw [show f32.ex false 0 = .num false 0 1 (-149) from rfl,num_value]
  simp

set_option maxRecDepth 4096 in
theorem f32_one : v[0x3f800000] = 1 := by
  norm_num [Ex.toRat,show f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) from rfl]

private theorem repr (hf : (f32.ex false x).fin = true) :
    ∃ s n q, f32.ex false x = .num s n 1 q := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  rw [Fmt.ex,ht]
  exact ⟨_,_,_,rfl⟩

theorem f32_pos (h : (f32.ex false x).pos = true) :
    (f32.ex false x).fin = true ∧ 0 < v[x] := by
  have hf : (f32.ex false x).fin = true := by
    cases he : f32.ex false x <;> rw [he] at h <;> first | rfl | contradiction
  obtain ⟨s,n,q,he⟩ := repr hf
  refine ⟨hf,?_⟩
  rw [he] at h ⊢
  cases s <;> cases n <;> first | contradiction | rw [num_value]; simp; positivity

theorem f32_cmp (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true) :
    (f32.ex false x).cmp (f32.ex false y) = some (compare v[x] v[y]) := by
  obtain ⟨s,n,q,h₀⟩ := repr hx
  obtain ⟨t,m,p,h₁⟩ := repr hy
  let a := Ex.over s n 1 (q-min q p)
  let b := Ex.over t m 1 (p-min q p)
  let e := (2 : ℝ)^(min q p)
  have he : 0 < e := by unfold e; positivity
  rw [h₀,h₁,over_rat _ _ (min_le_left q p),over_rat _ _ (min_le_right q p)]
  change some (compare a b) = some (compare ((a:ℝ)*e) ((b:ℝ)*e))
  rcases lt_trichotomy a b with h|h|h
  · rw [compare_lt_iff_lt.mpr h,compare_lt_iff_lt.mpr (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) he)]
  · simp [h]
  · rw [compare_gt_iff_gt.mpr h,compare_gt_iff_gt.mpr (mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) he)]

theorem f32_sub_zero_left (h : (AluOp.flt .sub f32 1 .rn false false).gives [0,x] w)
    (hw : x < 2^32) (hf : (f32.ex false x).fin = true) (hb : |v[x]| ≤ 2^127) :
    (f32.ex false w).fin = true ∧ v[w] = -v[x] := by
  obtain ⟨s,L,k,hl,hk,-,-,he⟩ := f32_finite_word hw hf
  have eq : |v[0]-v[x]| = (k:ℝ)*2^(L-23) := by
    rw [f32_zero,zero_sub,abs_neg,he,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),
      abs_of_pos (by positivity : (0:ℝ)<2^(L-23))]
    cases s <;> simp
  have h' := f32_sub_exact h rfl hf hk hl eq (by rwa [← eq,f32_zero,zero_sub,abs_neg])
  simpa only [f32_zero,zero_sub] using h'

theorem f32_fma_masked (h : (AluOp.flt .fma f32 1 .rn false false).gives [0xff800000,x,y] w)
    (hx : (f32.ex false x).pos = true) (hy : (f32.ex false y).fin = true) : w = 0xff800000 := by
  obtain ⟨s,n,q,h₀⟩ := repr (f32_pos hx).1
  obtain ⟨t,m,p,h₁⟩ := repr hy
  apply f32_scalar h
  simp only [List.map_cons,List.map_nil,h₀,h₁] at hx ⊢
  cases s <;> cases n <;> first | contradiction | rfl

#print axioms f32_cmp
#print axioms f32_sub_zero_left
#print axioms f32_fma_masked

end Lachesis.Float
