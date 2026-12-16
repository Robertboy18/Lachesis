import Proofs.FA4Clc.Output.Column
import Proofs.FA4.Output.Block.Finish

/-!
# The causal result on one pair of final words

The last saved maximum and sum reach the correction lane. The same
nonzero predicate guards the reciprocal's argument and the log's
result. Only the nonempty case needs an estimate for the logarithm.
-/

namespace Lachesis.FA4Clc

open Front
open Lachesis.Float (bf16 f32)
open FA4 (arg seqQ)
open FA4.Out (Row val κ attnO meanAbsV attnL Values)
open FA4.Out.Normalize (nonzero)
open FA4.Out.Softmax (single)
open FA4.Out.Online (Boundary Stream)

variable {ℓ : KLaunch} {d : KDecoded} {i e h b o l w : Nat} {s : Row} {W : Nat → Prop}

/-- The zero-length path bypasses the tensor load and conversion. -/
def Normalized (ℓ : KLaunch) (e : Nat) (s : Row) (W : Nat → Prop) (o : Nat) : Prop :=
  FA4.Out.seqK ℓ = 0 ∧ o = 0 ∨ ∀ w, W w → ∃ r hi lo z,
    Float.Holds .rcp true [if nonzero.apply [s.sum,0] = 0 then 0x3f800000 else s.sum] r ∧
    (single .mul).gives [w,r] (if e%2 = 0 then lo else hi) ∧
    (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).gives [hi,lo] z ∧
    o = bits z (16*(e%2)) 16

/-- K:6757–6759, :7134–7136, :7519–7541, using the same denominator
as the store of the normalized pair. -/
structure Final (ℓ : KLaunch) (e : Nat) (s : Row) (W : Nat → Prop) (o l : Nat) : Prop where
  normalized : Normalized ℓ e s W o
  log : ∃ g y z, Float.Holds .lg2 true [s.sum] g ∧
    (single .fma).gives [arg ℓ 9 0 4,s.m,g] y ∧ (single .mul).gives [y,0x3f317218] z ∧
    l = if nonzero.apply [s.sum,0] = 0 then 0xff800000 else z

private theorem Final.empty (hf : Final ℓ e s W o l)
    (hl : (f32.ex false s.sum).fin = true) (hz : val f32 s.sum = 0)
    (hw : W w) (hfin : (f32.ex false w).fin = true) (hw₀ : val f32 w = 0) :
    (bf16.ex false o).fin = true ∧ val bf16 o = 0 ∧ l = 0xff800000 := by
  obtain ⟨_,_,_,-,-,-,he⟩ := hf.log
  rw [FA4.Out.Normalize.zero hl hz,ite_eq_left (rfl : (0:Nat) = 0)] at he
  rcases hf.normalized with ⟨_,rfl⟩|calcO
  · exact ⟨rfl,by norm_num [val,Float.Ex.toRat,show bf16.ex false 0 = .num false 0 1 (-133) from rfl],he⟩
  obtain ⟨r,hi,lo,z,hr,hy,hc,rfl⟩ := calcO w hw
  rw [FA4.Out.Normalize.zero hl hz,ite_eq_left (rfl : (0:Nat) = 0)] at hr
  have h₁ : val f32 0x3f800000 = 1 := Float.f32_one
  obtain ⟨hr',-⟩ := hr.rcp_error rfl (by change (1:ℝ)/2 ≤ val f32 _; rw [h₁]; norm_num)
    (by change val f32 _ ≤ (2:ℝ)^29; rw [h₁]; norm_num)
  have hw' : val f32 w * val f32 r = 0 := by rw [hw₀,zero_mul]
  obtain ⟨hy',he',-⟩ := Float.f32_mul hy hfin hr' (by
    change |val f32 w * val f32 r| ≤ _; rw [hw']; norm_num)
  have hy₀ : val f32 (if e%2 = 0 then lo else hi) = 0 := Float.f32_nearest_zero hy' he' hw'
  obtain ⟨hfin',-,-,h₀⟩ := bfloat_converted hc (Nat.mod_lt e (by decide : 0 < 2)) hy'
    (by rw [hy₀]; norm_num)
  exact ⟨hfin',h₀ hy₀,he⟩

theorem Final.estimate (hf : Final ℓ e s W o l) (hv : Values bf16 ℓ d) (hs : TileShape ℓ d)
    (hi : i < seqQ ℓ)
    (run : ∀ hu : κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b ≤ 2^10,
      Stream (Values.column hv hs hi e hu) (visits ℓ i-1) s W) :
    FA4Clc.estimate ℓ d i e h b o l := by
  have last (hu : κ bf16 (1/2^126) ℓ d (kept ℓ i) i h b ≤ 2^10) :
      ∃ w, W w ∧ Boundary (Values.column hv hs hi e hu) (visits ℓ i) 0 s.m s.sum w := by
    obtain ⟨w,hw,hb⟩ := (run hu).eval
    have hv' := (hs.visit_bounds hi).1
    rw [show (Values.column hv hs hi e hu).start (visits ℓ i-1) = 0 by
      change 128*(visits ℓ i-1-(visits ℓ i-1)) = 0; omega,
      Nat.sub_add_cancel hv'] at hb
    exact ⟨w,hw,hb⟩
  unfold FA4Clc.estimate
  dsimp only
  split
  next h₀ =>
    obtain ⟨w,hw,hb⟩ := last (by simp [κ,h₀,FA4.Out.maxOver])
    obtain ⟨-,hl,ho⟩ := hb.empty h₀.le
    exact hf.empty hb.denominator hl hw hb.numerator ho
  next hn =>
    intro hu
    have ha := Nat.pos_of_ne_zero hn
    have hpos := hs.positive hi ha
    let n := kept ℓ i
    obtain ⟨w,hw,hb⟩ := last hu
    obtain ⟨hl,ht,hlog,hout⟩ := hb.finish ha
      (O := attnO bf16 ℓ d n i e h b) (A := meanAbsV bf16 ℓ d n i e h b) (L := attnL bf16 ℓ d n i h b)
      (by simp only [Values.column,loaded,ite_eq_left hpos]; rfl)
      (by simp only [Values.column,loaded,ite_eq_left hpos]; rfl) rfl
    have hk : 0 < FA4.Out.seqK ℓ := (kept_iff.mp ha).1
    obtain ⟨r,hi,lo,z,hr,hy,hc,rfl⟩ :=
      (hf.normalized.resolve_left fun h => hk.ne' h.1) w hw
    obtain ⟨g,y,z',hg,hfma,hm,he⟩ := hf.log
    rw [FA4.Out.Normalize.test hl ht,ite_eq_right (by decide : (1:Nat) ≠ 0)] at hr he
    rw [he]
    obtain ⟨hf₁,ho⟩ := hout hr hy hc
    obtain ⟨hf₂,hL⟩ := hlog hg hfma hm
    exact ⟨hf₁,hf₂,ho,hL⟩

#print axioms Final.estimate

end Lachesis.FA4Clc
