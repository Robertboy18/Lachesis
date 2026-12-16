import Proofs.FA4.Output.Normalize.Graph
import Proofs.Kit.Value.Registers.Lane
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Convert

/-!
# One normalized scalar in an executed pair

Retain the zero test until the numerical argument. Follow only the selected component
through its own product and tensor input. Its neighbour's range and
finiteness do not enter the argument.
-/

namespace Lachesis.FA4.Out.Normalize

open Lachesis.Flow Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Float (f32 f16_convert_lt)
open Origin (Gives Refines)
open Softmax (imm single convert)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u}
  {i sum g q e r n w : Nat} {p : Origin}

theorem read_sum {dst : Nat} (hs : (x.st (i+1)).regs dst = some sum) :
    Refines x i (.source 1 (.reg dst)) {sum} :=
  fun _ hv => Option.some.inj ((Origin.gives_source.mp hv).symm.trans hs)

theorem argument_refines (hs : Refines x i p {sum}) :
    Refines x i (argument p) {if nonzero.apply [sum,0] = 0 then 0x3f800000 else sum} := by
  have ht := Refines.binary (o := nonzero) rfl hs (Refines.imm 0)
  exact Refines.ternary (o := .selp) rfl hs (Refines.imm 0x3f800000) ht

theorem factor (hs : Refines x i p {sum})
    (h : Gives x i (reciprocal p) r) :
    Float.Holds .rcp true [if nonzero.apply [sum,0] = 0 then 0x3f800000 else sum] r :=
  (argument_refines hs).approx h

/-- The pack and subsequent split of two half2 words preserve the
conversion's entire result, including unspecified NaN halves. -/
theorem pair_word {inv : Origin → Origin} (hg : Gives x i (source g q p inv) n) :
    ∃ y, Gives x i (converted (load g) convert q p inv) y ∧ y < 2^32 ∧ n%2^32 = y := by
  obtain ⟨_,h,rfl⟩ := Origin.gives_part.mp hg
  obtain ⟨y,hy,he⟩ := h.part_input (show q%2 < 2 by omega)
  have hv : Gives x i (converted (load g) convert q p inv) y := by
    split at hy
    · rwa [show 2*(q/2) = q by omega] at hy
    · rwa [show 2*(q/2)+1 = q by omega] at hy
  obtain ⟨_,_,-,-,hc⟩ := hv.binary
  have hl := f16_convert_lt hc
  exact ⟨y,hv,hl,by rw [he,Nat.mod_mod,Nat.mod_eq_of_lt hl]⟩

/-- Preserve the word at the reciprocal origin before imposing a
numerical conclusion or a choice of approximation function on it. -/
theorem scalar_at {read : Nat → Nat} {op : AluOp} {inv : Origin → Origin}
    (input : ∀ v, Gives x i (.tensor (read (e/16)) (e%16)) v → v = w ∧ v < 2^32)
    (hg : Gives x i (converted read op (e/2) p inv) n) :
    ∃ r hi lo, Gives x i (inv p) r ∧
      (single .mul).gives [w,r%2^32] (if e%2 = 0 then lo else hi) ∧ op.gives [hi,lo] n := by
  obtain ⟨hi,lo,hh,hl,hc⟩ := hg.binary
  have hpart : Gives x i (.part (multiply read (e/2) p inv) (32*(e%2)) 32)
      (if e%2 = 0 then lo else hi) := by
    rcases Nat.mod_two_eq_zero_or_one e with h|h <;> rw [h] <;> first | exact hl | exact hh
  unfold multiply Softmax.pair Softmax.packed at hpart
  obtain ⟨v,r,hv,hr,hmul⟩ := hpart.binary_lane (show e%2 < 2 by omega)
  rw [ite_self] at hr
  rw [show e/2/8 = e/16 by omega] at hv
  have hload : Gives x i (.tensor (read (e/16)) (e%16)) v := by
    split at hv
    · rwa [show 2*(e/2%8) = e%16 by omega] at hv
    · rwa [show 2*(e/2%8)+1 = e%16 by omega] at hv
  obtain ⟨rfl,hv'⟩ := input v hload
  rw [Nat.mod_eq_of_lt hv'] at hmul
  exact ⟨r,hi,lo,hr,hmul,hc⟩

theorem scalar {read : Nat → Nat} {op : AluOp}
    (input : ∀ v, Gives x i (.tensor (read (e/16)) (e%16)) v → v = w ∧ v < 2^32)
    (hs : Refines x i p {sum}) (hg : Gives x i (converted read op (e/2) p) n) :
    ∃ r hi lo, Float.Holds .rcp true [if nonzero.apply [sum,0] = 0 then 0x3f800000 else sum] r ∧
      (single .mul).gives [w,r] (if e%2 = 0 then lo else hi) ∧ op.gives [hi,lo] n := by
  obtain ⟨r,hi,lo,hr,hmul,hc⟩ := scalar_at (e:=e) input hg
  have hf := factor hs hr
  rw [Nat.mod_eq_of_lt hf.1] at hmul
  exact ⟨r,hi,lo,hf,hmul,hc⟩

#print axioms test
#print axioms pair_word
#print axioms scalar

end Lachesis.FA4.Out.Normalize
