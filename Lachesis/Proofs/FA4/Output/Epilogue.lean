import Proofs.FA4.Output.Block
import Proofs.FA4.Output.Block.Finish

/-! # Normalizing the last PV result of a static tile -/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Lachesis.FA4.Matrix (Block)
open Softmax (single convert)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile e : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ M : ℝ}

theorem Invariant.estimate (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (hz : b.z+1 = keys ℓ) (he : e < 128) (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size f16 0 ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hm : ∀ j < seqK ℓ, |input f16 ℓ d 7 j e (head ℓ tile) (batch ℓ tile)| ≤ M) :
    (f32.ex false s.sum).fin = true ∧ 0 < val f32 s.sum ∧
    (∀ {g y z}, Float.Holds .lg2 true [s.sum] g →
      (single .fma).gives [arg ℓ 9 0 4,s.m,g] y → (single .mul).gives [y,0x3f317218] z →
      (f32.ex false z).fin = true ∧
        |val f32 z-attnL f16 ℓ d (seqK ℓ) i (head ℓ tile) (batch ℓ tile)| ≤
          logError (keys ℓ) κ + |attnL f16 ℓ d (seqK ℓ) i (head ℓ tile) (batch ℓ tile)|/2^22) ∧
    ∃ w, AccWord f G b true 7 (t.2.val%128) e w ∧
      ∀ {r hi lo z}, Float.Holds .rcp true [s.sum] r →
        (single .mul).gives [w,r] (if e%2 = 0 then lo else hi) → convert.gives [hi,lo] z →
        let v := bits z (16*(e%2)) 16
        (f16.ex false v).fin = true ∧
          |val f16 v-attnO f16 ℓ d (seqK ℓ) i e (head ℓ tile) (batch ℓ tile)| ≤
            Precision.half.error (keys ℓ) κ (meanAbsV f16 ℓ d (seqK ℓ) i e (head ℓ tile) (batch ℓ tile)) M := by
  obtain ⟨m,hM,hm₀,hm',hm⟩ := hv.column hm
  let a := hv.problem hu hκ hm₀ hm' hm
  obtain ⟨w,hw,hb⟩ := (h.stream H hv hp ht hi he hu hκ hm₀ hm' hm).eval
  rw [show a.start b.z = 0 by change 128*(keys ℓ-1-b.z) = 0; omega,hz] at hb
  obtain ⟨hl,hpos,hlog,hout⟩ := hb.finish hv.keys.1
    (O := attnO f16 ℓ d (seqK ℓ) i e (head ℓ tile) (batch ℓ tile))
    (A := meanAbsV f16 ℓ d (seqK ℓ) i e (head ℓ tile) (batch ℓ tile))
    (L := attnL f16 ℓ d (seqK ℓ) i (head ℓ tile) (batch ℓ tile)) rfl rfl rfl
  refine ⟨hl,hpos,hlog,w,hw,?_⟩
  intro r hi lo z hr hy hc
  obtain ⟨hf,he'⟩ := hout hr hy hc
  refine ⟨hf,he'.trans ?_⟩
  change Precision.half.error (keys ℓ) κ (meanAbsV f16 ℓ d (seqK ℓ) i e (head ℓ tile) (batch ℓ tile)) m ≤ _
  unfold Precision.error
  simp only [Precision.half]
  gcongr

#print axioms Invariant.estimate

end Lachesis.FA4.Out
