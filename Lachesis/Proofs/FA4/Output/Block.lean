import Proofs.FA4.Output.Block.Advance
import Proofs.FA4.Output.Block.Reference
import Proofs.FA4.Output.Correction

/-!
# Every key block of the execution satisfies the row recurrence

The predecessor is obtained on the same softmax tape. Its accumulator
is followed through the correction lane, including the possible bypass,
to the next PV group. The last group exposes an actual tensor-memory
writer for each output column.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32)
open Lachesis.FA4.Matrix (Block)
open Online (Steps)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile e : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ M : ℝ}

theorem Invariant.steps (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (he : e < 128) (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hm' : M ≤ 2^15) (hm : ∀ j < seqK ℓ, |inV ℓ d j e (head ℓ tile) (batch ℓ tile)| ≤ M) :
    (f32.ex false s.sum).fin = true ∧
    ∃ w, AccWord f G b true 7 (t.2.val%128) e w ∧ (f32.ex false w).fin = true ∧
      Steps (seqK ℓ) (fun j => scale ℓ*score ℓ d i j (head ℓ tile) (batch ℓ tile))
        (fun j => inV ℓ d j e (head ℓ tile) (batch ℓ tile)) κ M (b.z+1)
        (128*(keys ℓ-1-b.z)) (scale ℓ*val f32 s.m) (val f32 s.sum) (val f32 w) := by
  induction hz : b.z generalizing b s with
  | zero =>
    obtain ⟨-,hl,ha,ho,-⟩ := h.base hv hz
    rw [← hz]
    refine h.advance H hv hp ht hi he hu hκ hm' hm (u := 0)
      (by rw [hl]; rfl) rfl (fun _ _ => .inl ⟨ha,ho e he⟩) ?_
    rw [hz,hl,ite_eq_left rfl,show val f32 0 = 0 from Float.f32_zero]
    exact .zero _
  | succ z ih =>
    rw [← hz]
    obtain ⟨a,ha,s',rfl,h'⟩ := h.previous H hv hp (by omega)
    obtain ⟨hl,u,hw,hf,prev⟩ := ih h' ht hi (Nat.succ.inj hz)
    obtain ⟨ho,hs⟩ := h'.next ha h H hp
    refine h.advance H hv hp ht hi he hu hκ hm' hm (u := u) (hs.symm ▸ hl) hf
      (fun hf' hu' => h'.rescale ha h H hf' hu' he hw) ?_
    rw [ite_eq_right (show (a.next ha).z ≠ 0 from Nat.succ_ne_zero _),ho,hs,
      show 128*(keys ℓ-1-(a.next ha).z)+128 = 128*(keys ℓ-1-a.z) by
        change 128*(keys ℓ-1-(a.z+1))+128 = _
        omega]
    rw [← Nat.succ.inj hz] at prev
    exact prev

#print axioms Invariant.steps

end Lachesis.FA4.Out
