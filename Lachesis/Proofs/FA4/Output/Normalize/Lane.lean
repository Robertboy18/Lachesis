import Proofs.FA4.Output.Normalize.Graph
import Proofs.Kit.Value.Registers.Lane
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Convert

/-!
# One normalized scalar in an executed pair

A positive sum survives the zero test. Follow only the requested half
through its own product and tensor input. Its neighbour's range and
finiteness do not enter the argument.
-/

namespace Lachesis.FA4.Out.Normalize

open Lachesis.Flow Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Float (f32 f32_cmp f32_zero f16_convert_lt)
open Origin (Gives Refines)
open Softmax (imm single convert)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {c : Nat} {b : Block ℓ c}
  {i dst sum g q e r n w : Nat} {p : Origin}

theorem test (hf : (f32.ex false sum).fin = true) (hu : 0 < val f32 sum) :
    nonzero.apply [sum,0] = 1 := by
  have hh : ((f32.ex false 0).toRat : ℝ) < ((f32.ex false sum).toRat : ℝ) := f32_zero.trans_lt hu
  rw [nonzero,AluOp.apply,f32_cmp hf rfl,compare_gt_iff_gt.mpr hh]
  rfl

private theorem factor (hs : (x.st (i+1)).regs dst = some sum)
    (hf : (f32.ex false sum).fin = true) (hu : 0 < val f32 sum)
    (h : Gives x i (reciprocal (.source 1 (.reg dst))) r) : Float.Holds .rcp true [sum] r := by
  have hr : Refines x i (.source 1 (.reg dst)) {sum} :=
    fun _ v => Option.some.inj ((Origin.gives_source.mp v).symm.trans hs)
  have ht := Refines.binary (o := nonzero) rfl hr (Refines.imm 0)
  rw [test hf hu] at ht
  exact (Refines.ternary (o := .selp) rfl hr (Refines.imm 0x3f800000) ht).approx h

/-- The pack and subsequent split of two half2 words preserve the
conversion's entire result, including unspecified NaN halves. -/
theorem pair_word (hg : Gives x i (source g q p) n) :
    ∃ y, Gives x i (converted g q p) y ∧ y < 2^32 ∧ n%2^32 = y := by
  obtain ⟨_,h,rfl⟩ := Origin.gives_part.mp hg
  obtain ⟨y,hy,he⟩ := h.part_input (show q%2 < 2 by omega)
  have hv : Gives x i (converted g q p) y := by
    split at hy
    · rwa [show 2*(q/2) = q by omega] at hy
    · rwa [show 2*(q/2)+1 = q by omega] at hy
  obtain ⟨_,_,-,-,hc⟩ := hv.binary
  have hl := f16_convert_lt hc
  exact ⟨y,hv,hl,by rw [he,Nat.mod_mod,Nat.mod_eq_of_lt hl]⟩

theorem scalar (H : History d f G) (ht : Matrix.Correction c u) (hz : b.z+1 = keys ℓ)
    (he : e < 128) (hw : AccWord f G b true 7 (u.2.val%128) e w)
    (hp : f.pos u (i+load b.g (e/16)) = b.lane .drain (e/16))
    (hs : (x.st (i+1)).regs dst = some sum)
    (hf : (f32.ex false sum).fin = true) (hu : 0 < val f32 sum)
    (hg : Gives x i (converted b.g (e/2) (.source 1 (.reg dst))) n) :
    ∃ r hi lo, Float.Holds .rcp true [sum] r ∧
      (single .mul).gives [w,r] (if e%2 = 0 then lo else hi) ∧ convert.gives [hi,lo] n := by
  obtain ⟨hi,lo,hh,hl,hc⟩ := hg.binary
  have hpart : Gives x i (.part (multiply b.g (e/2) (.source 1 (.reg dst))) (32*(e%2)) 32)
      (if e%2 = 0 then lo else hi) := by
    rcases Nat.mod_two_eq_zero_or_one e with h|h <;> rw [h] <;> first | exact hl | exact hh
  unfold multiply Softmax.pair Softmax.packed at hpart
  obtain ⟨v,r,hv,hr,hmul⟩ := hpart.binary_lane (show e%2 < 2 by omega)
  rw [ite_self] at hr
  have hr' := factor hs hf hu hr
  rw [show e/2/8 = e/16 by omega] at hv
  have hload : Gives x i (.tensor (load b.g (e/16)) (e%16)) v := by
    split at hv
    · rwa [show 2*(e/2%8) = e%16 by omega] at hv
    · rwa [show 2*(e/2%8)+1 = e%16 by omega] at hv
  have hw' : AccWord f G b true 7 (u.2.val%128) (16*(e/16)+e%16) w := by
    rwa [Nat.div_add_mod]
  obtain ⟨rfl,hv'⟩ := H.output_load ht rfl (.inr ⟨rfl,hz⟩) (by omega) (by omega) hw' hp hload
  rw [Nat.mod_eq_of_lt hv',Nat.mod_eq_of_lt hr'.1] at hmul
  exact ⟨r,hi,lo,hr',hmul,hc⟩

#print axioms test
#print axioms pair_word
#print axioms scalar

end Lachesis.FA4.Out.Normalize
