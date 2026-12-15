import Proofs.FA4.Output.Block.Product
import Proofs.FA4.Output.Block.Weights
import Proofs.FA4.Output.PV

/-!
# From a row visit to the online reduction

The O word is observed at the last PV product, after the eighth D15
rounding. The next visit has a separate incoming word because the
correction lane may have applied a rescale in between.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Lachesis.FA4.Matrix (Block)
open Online (Steps)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile e u : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ M : ℝ}

theorem Invariant.advance (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (he : e < 128) (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hm' : M ≤ 2^15) (hm : ∀ j < seqK ℓ, |inV ℓ d j e (head ℓ tile) (batch ℓ tile)| ≤ M)
    (hl : (f32.ex false s.prev).fin = true) (hf : (f32.ex false u).fin = true)
    (hc : (f32.ex false s.factor).fin = true → val f32 s.factor ≤ 1 →
      (s.factor = 0x3f800000 ∧ s.O e = u) ∨ (Softmax.single .mul).gives [u,s.factor] (s.O e))
    (prev : Steps (seqK ℓ) (fun j => scale ℓ*score ℓ d i j (head ℓ tile) (batch ℓ tile))
      (fun j => inV ℓ d j e (head ℓ tile) (batch ℓ tile)) κ M
      b.z (128*(keys ℓ-1-b.z)+128)
      (if b.z = 0 then scale ℓ*val f32 s.m else scale ℓ*val f32 s.old)
      (val f32 s.prev) (val f32 u)) :
    (f32.ex false s.sum).fin = true ∧
    ∃ w, AccWord f G b true 7 (t.2.val%128) e w ∧ (f32.ex false w).fin = true ∧
      Steps (seqK ℓ) (fun j => scale ℓ*score ℓ d i j (head ℓ tile) (batch ℓ tile))
        (fun j => inV ℓ d j e (head ℓ tile) (batch ℓ tile)) κ M (b.z+1)
        (128*(keys ℓ-1-b.z)) (scale ℓ*val f32 s.m) (val f32 s.sum) (val f32 w) := by
  obtain ⟨p,hcv,hpv⟩ := h.pv H hv.toTileShape he
  obtain ⟨ha,hg,hP,hp',hw⟩ := h.weights H hv hp ht hi hu hκ hcv
  obtain ⟨_,_,-,soft⟩ := h.softmax
  have hz (hz : b.z = 0) : val f32 s.prev = 0 := by
    rw [(h.base hv hz).2.1]
    exact Float.f32_zero
  let V := fun j => word16 ℓ d 7 [e,j,head ℓ tile,batch ℓ tile]
  obtain ⟨htotal,w,hw',hfin,hstep⟩ := Steps.block (V := V) prev (b.hz.trans_le hv.counts.2.1)
    (hv.budget hκ) hu ((abs_nonneg _).trans (hm 0 hv.keys.1)) hm' (fun _ => hv.finite 7 (by simp) _) hm
    hl hz hf ha hg (hc ha hg.le) soft.total hP hp' hw
  rw [ht] at hpv
  exact ⟨htotal,w,hpv w hw',hfin,hstep⟩

#print axioms Invariant.advance

end Lachesis.FA4.Out
