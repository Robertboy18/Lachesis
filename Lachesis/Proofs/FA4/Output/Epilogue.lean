import Proofs.FA4.Output.Block
import Proofs.FA4.Output.Row

/-!
# Rounding the final row

Apply the row theorem at the last PV word. Its denominator range
justifies both approximate instructions. The preconversion estimate
controls the chosen half independently of the other lane of its pair.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Lachesis.FA4.Matrix (Block)
open Softmax (single convert)

private theorem log_constant :
    |val f32 0x3f317218| ≤ 1 ∧
    |val f32 0x3f317218-Real.log 2| ≤ 0.05/2^24 * Real.log 2 := by
  have he : val f32 0x3f317218 = 11629080 / 2^24 := by
    norm_num [val, Float.Ex.toRat,
      show f32.ex false 0x3f317218 = .num false 11629080 1 (-24) from rfl]
  have h := abs_le.mp Real.log_two_near_10
  rw [he]
  exact ⟨by norm_num,abs_le.mpr (by constructor <;> linarith only [h.1,h.2])⟩

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile e : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ M : ℝ}

private theorem log_round {m l g y z a : Nat}
    (ha : (f32.ex false a).fin = true) (hf : (f32.ex false m).fin = true)
    (hm : |val f32 a*val f32 m| ≤ 2^10) (hl : (f32.ex false l).fin = true)
    (hr : 1/2 ≤ val f32 l ∧ val f32 l ≤ 2^29)
    (hg : Float.Holds .lg2 true [l] g)
    (hy : (single .fma).gives [a,m,g] y)
    (hz : (single .mul).gives [y,0x3f317218] z) :
    let u := val f32 a*val f32 m+val f32 g
    let v := val f32 y*val f32 0x3f317218
    (f32.ex false z).fin = true ∧
      |val f32 g-Real.logb 2 (val f32 l)| ≤ 29*(5/2^24+4/2^48)+1/2^125 ∧
      |val f32 y-u| ≤ |u|/2^24+1/2^150 ∧
      |val f32 z-v| ≤ |v|/2^24+1/2^150 := by
  intro u v
  obtain ⟨hg',he⟩ := hg.lg2_error hl hr.1 hr.2
  change |val f32 g-Real.logb 2 (val f32 l)| ≤ _ at he
  have h₁ : |val f32 g| ≤ 30 := by
    linarith only [he,Float.logb_two_abs hr.1 hr.2,
      abs_sub_abs_le_abs_sub (val f32 g) (Real.logb 2 (val f32 l))]
  have hu : |u| ≤ 1054 := (abs_add_le _ _).trans (by linarith only [hm,h₁])
  obtain ⟨hf',h₂⟩ := Float.f32_fma hy ha hf hg' (hu.trans (by norm_num))
  have he' : |val f32 y-u| ≤ |u|/2^24+1/2^150 :=
    h₂.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have hv : |v| ≤ 2^120 := by
    unfold v
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) log_constant.1).trans ?_
    linarith only [hu,he',abs_sub_abs_le_abs_sub (val f32 y) u]
  obtain ⟨hz',h₃,-⟩ := Float.f32_mul hz hf' rfl hv
  exact ⟨hz',he,he',h₃.trans (max_le_add_of_nonneg (by positivity) (by positivity))⟩

private theorem divide_round {w l y r : Nat}
    (hw : (f32.ex false w).fin = true) (ho : |val f32 w| ≤ 2^45)
    (hl : (f32.ex false l).fin = true) (hu : 1/2 ≤ val f32 l ∧ val f32 l ≤ 2^29)
    (hr : Float.Holds .rcp true [l] r) (hy : (single .mul).gives [w,r] y) :
    let u := val f32 w*val f32 r
    (f32.ex false y).fin = true ∧
      |val f32 r-(val f32 l)⁻¹| ≤ 3.1/2^24*(val f32 l)⁻¹ ∧
      |val f32 y-u| ≤ |u|/2^24+1/2^150 := by
  intro u
  obtain ⟨hf,hp,he⟩ := hr.rcp_error hl hu.1 hu.2
  change 0 < val f32 r at hp
  change |val f32 r-(val f32 l)⁻¹| ≤ 3.1/2^24*(val f32 l)⁻¹ at he
  have hm : |val f32 r| ≤ 3 := by
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hu.1
    rw [one_div (val f32 l)] at h
    rw [abs_of_pos hp]
    linarith only [h,(abs_le.mp he).2]
  have hi : |u| ≤ 2^120 := by
    unfold u
    rw [abs_mul]
    exact (mul_le_mul ho hm (abs_nonneg _) (by positivity)).trans (by norm_num)
  obtain ⟨hy',he',-⟩ := Float.f32_mul hy hw hf hi
  exact ⟨hy',he,he'.trans (max_le_add_of_nonneg (by positivity) (by positivity))⟩

theorem Invariant.estimate (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (hz : b.z+1 = keys ℓ) (he : e < 128) (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hm : ∀ j < seqK ℓ, |inV ℓ d j e (head ℓ tile) (batch ℓ tile)| ≤ M) :
    (f32.ex false s.sum).fin = true ∧ 0 < val f32 s.sum ∧
    (∀ {g y z}, Float.Holds .lg2 true [s.sum] g →
      (single .fma).gives [arg ℓ 9 0 4,s.m,g] y → (single .mul).gives [y,0x3f317218] z →
      (f32.ex false z).fin = true ∧
        |val f32 z-attnL ℓ d i (head ℓ tile) (batch ℓ tile)| ≤
          epsL ℓ κ + |attnL ℓ d i (head ℓ tile) (batch ℓ tile)|/2^22) ∧
    ∃ w, AccWord f G b true 7 (t.2.val%128) e w ∧
      ∀ {r hi lo z}, Float.Holds .rcp true [s.sum] r →
        (single .mul).gives [w,r] (if e%2 = 0 then lo else hi) → convert.gives [hi,lo] z →
        let v := bits z (16*(e%2)) 16
        (f16.ex false v).fin = true ∧
          |val f16 v-attnO ℓ d i e (head ℓ tile) (batch ℓ tile)| ≤
            errorO (keys ℓ) κ (meanAbsV ℓ d i e (head ℓ tile) (batch ℓ tile)) M := by
  obtain ⟨m,hM,hm₀,hm',hm⟩ := hv.column hm
  have hk := hv.budget hκ
  obtain ⟨-,hf,-,hr,href⟩ := h.reference H hv hp ht hi hκ
  obtain ⟨hl,w,hw,hf',hs⟩ := h.steps H hv hp ht hi he hu hκ hm' hm
  rw [hz,show 128*(keys ℓ-1-b.z) = 0 by omega] at hs
  obtain ⟨-,hb,hn⟩ := hv.counts
  obtain ⟨hh,hL,hO⟩ := row_bound hs hn hb hk hu hm₀ hm' hm href
    (O := attnO ℓ d i e (head ℓ tile) (batch ℓ tile))
    (A := meanAbsV ℓ d i e (head ℓ tile) (batch ℓ tile))
    (L := attnL ℓ d i (head ℓ tile) (batch ℓ tile)) rfl rfl rfl
  refine ⟨hl,by linarith only [hh.1],?_,w,hw,?_⟩
  · intro g y z hg hy hz
    obtain ⟨hfin,h₁,h₂,h₃⟩ :=
      log_round (Float.f32_pos hv.scale).1 hf (hr.trans hu) hl hh hg hy hz
    exact ⟨hfin,hL h₁ h₂ log_constant.2 h₃⟩
  · intro r hi lo z hr hy hc
    have ho := (hs.bounds hb hk hu ((abs_nonneg _).trans (hm 0 hv.keys.1)) hm' hm).2.2
    obtain ⟨hy',h₁,h₂⟩ := divide_round hf' ho hl hh hr hy
    obtain ⟨hb',h₃⟩ := hO h₁ h₂
    obtain ⟨hfin,h₄,-⟩ := Float.f16_convert hc (by omega : e%2 < 2) hy' hb'
    refine ⟨hfin,(h₃ h₄ (Float.f16_gap hfin)).trans ?_⟩
    unfold errorO
    gcongr

#print axioms Invariant.estimate

end Lachesis.FA4.Out
