import Proofs.FA4.Output.Block.Sum
import Proofs.FA4.Output.Row.Induction
import Proofs.Kit.Value.ChainError

/-!
# A numerical step with the actual PV input word

The final piece of the preceding PV group is multiplied by the
new factor before the first piece of this group, or carried unchanged
when the ballot skips correction. In either case D15 starts from C.
An inactive key needs a finite value, but no column magnitude bound.
-/

namespace Lachesis.FA4.Out.Online

open Lachesis.Float (f32 f16)
open Softmax (single RowSum)
open Finset (range)

variable {o C a : Nat}

private theorem correction (hf : (f32.ex false o).fin = true)
    (ho : |val f32 o| ≤ 2^45) (ha : (f32.ex false a).fin = true)
    (hl : 0 ≤ val f32 a) (hu : val f32 a ≤ 1)
    (hc : (a = 0x3f800000 ∧ C = o) ∨ (single .mul).gives [o,a] C) :
    ((f32.ex false C).fin = true ∧ |val f32 C| ≤ 2^125) ∧
      |val f32 C-val f32 a*val f32 o| ≤ |val f32 a*val f32 o|/2^24 + 1/2^150 := by
  rcases hc with ⟨rfl,rfl⟩|hc
  · rw [show val f32 0x3f800000 = 1 from Float.f32_one,one_mul,sub_self,abs_zero]
    exact ⟨⟨hf,ho.trans (by norm_num)⟩,by positivity⟩
  have h₀ : |val f32 o*val f32 a| ≤ 2^45 := by
    rw [abs_mul,abs_of_nonneg hl]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans ho
  obtain ⟨hf',he,-⟩ := Float.f32_mul hc hf ha (h₀.trans (by norm_num))
  rw [mul_comm (val f32 a)]
  have hh : |val f32 C-val f32 o*val f32 a| ≤ |val f32 o*val f32 a|/2^24+1/2^150 :=
    he.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  exact ⟨⟨hf',by linarith only [h₀,hh,abs_sub_abs_le_abs_sub (val f32 C) (val f32 o*val f32 a)]⟩,hh⟩

variable {n b z prev total : Nat} {P p V : Nat → Nat} {s : Nat → ℝ} {κ M r r' : ℝ}

theorem Steps.block
    (h : Steps n s (fun j => val f16 (V j)) κ M z (b+128) r (val f32 prev) (val f32 o))
    (hz : z+1 ≤ 8192) (hk : 0 ≤ κ) (hu : κ ≤ 2^10)
    (hm : 0 ≤ M) (hm' : M ≤ 2^15)
    (hf : ∀ j, (f16.ex false (V j)).fin = true)
    (hv : ∀ j < n, |val f16 (V j)| ≤ M)
    (hl : (f32.ex false prev).fin = true) (h₀ : z = 0 → val f32 prev = 0)
    (ho : (f32.ex false o).fin = true)
    (ha : (f32.ex false a).fin = true) (hg : Move (r'-r) (val f32 a))
    (hc : (a = 0x3f800000 ∧ C = o) ∨ (single .mul).gives [o,a] C)
    (hs : RowSum (z == 0) prev a P total)
    (hP : ∀ k < 128, P k < 2^32 ∧ (f32.ex false (P k)).fin = true ∧
      0 ≤ val f32 (P k) ∧ val f32 (P k) ≤ 257)
    (hp : ∀ k < 128, (f16.ex false (p k)).fin = true ∧ 0 ≤ val f16 (p k) ∧
      (val f16 (p k) ≠ 0 → b+k < n))
    (hw : Probabilities n b s r' κ (fun k => val f32 (P k)) (fun k => val f16 (p k))) :
    (f32.ex false total).fin = true ∧
    ∃ w, Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300⟩ Numerics.blackwell)
      p (fun k => V (b+k)) C 8 = some w ∧ (f32.ex false w).fin = true ∧
      Steps n s (fun j => val f16 (V j)) κ M (z+1) b r' (val f32 total) (val f32 w) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.bounds (by omega) hk hu hm hm' hv
  obtain ⟨hC,he⟩ := correction ho h₃ ha hg.nonneg hg.le hc
  obtain ⟨hfin,hpos,herr⟩ := hs.error hl ha (mul_nonneg h₁ hg.nonneg)
    ((mul_le_of_le_one_right h₁ hg.le).trans (h₂.trans (by norm_num))) (fun e => h₀ (beq_iff_eq.mp e)) hP
  obtain ⟨w,hc',hf',hsize,hpv⟩ := Numerics.chain_pv (a := p) (b := fun k => V (b+k)) (j := 8)
    (fun k h => (hp k h).1) (fun k _ => hf _) hC (by decide) hm
    (fun k h => (hp k h).2.1) (fun k h h' => hv _ ((hp k h).2.2 h'))
  rw [Nat.cast_ofNat,show (10:ℝ)*8 = 80 by norm_num] at hpv
  have hwin : (8:ℝ)/2^25 * min M (M/2^10 + 1/2^24) ≤ 8/2^25*M :=
    mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
  exact ⟨hfin,w,hc',hf',.step h hg hw hpos herr he hsize (hpv.trans (add_le_add le_rfl hwin))⟩

#print axioms Steps.block

end Lachesis.FA4.Out.Online
