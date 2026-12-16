import Proofs.FA4.Output.Block.Advance
import Proofs.FA4.Output.Block.Reference
import Proofs.FA4.Output.Correction
import Proofs.FA4.Output.PV

/-!
# The fixed tile stream

The predecessor is obtained on the same softmax tape. Its accumulator
is followed through the correction lane, including the possible bypass,
to the next PV group. The last group exposes an actual tensor-memory
writer for each output column.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Lachesis.FA4.Matrix (Block)
open Online (Column Stream Frame)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile e : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ M : ℝ}

noncomputable def TileInputs.problem (hv : TileInputs ℓ d) (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, Out.scale ℓ*size f16 0 ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hm₀ : M = 0 ∨ 1/2^24 ≤ M) (hm' : M ≤ 2^15)
    (hm : ∀ j < seqK ℓ, |input f16 ℓ d 7 j e (head ℓ tile) (batch ℓ tile)| ≤ M) : Column where
  fmt := f16
  precision := .half
  scale := arg ℓ 9 0 4
  n := seqK ℓ
  B := FA4.keys ℓ
  e := e
  score j := Out.scale ℓ*Out.score f16 ℓ d i j (head ℓ tile) (batch ℓ tile)
  V j := word16 ℓ d 7 [e,j,head ℓ tile,batch ℓ tile]
  κ := κ
  M := M
  width := Nat.mod_lt _ (by decide : 0 < 256^4)
  positive := hv.scale
  count := hv.counts.2.1
  cover := hv.counts.2.2
  budget := ⟨hv.budget hκ,hu⟩
  magnitude := ⟨hm₀.imp_right (fun h => ⟨le_trans (by norm_num : (1:ℝ)/2^25 ≤ 1/2^24) h,
    le_trans (by norm_num : (1:ℝ)/2^104 ≤ 1/2^24) h⟩),hm'⟩
  operand _ := .half (hv.finite 7 (by simp) _)
  bound := hm
  format := .inl ⟨rfl,rfl⟩
  rounding := half_converted

theorem Invariant.stream (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (he : e < 128) (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size f16 0 ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hm₀ : M = 0 ∨ 1/2^24 ≤ M) (hm' : M ≤ 2^15)
    (hm : ∀ j < seqK ℓ, |input f16 ℓ d 7 j e (head ℓ tile) (batch ℓ tile)| ≤ M) :
    Stream (hv.problem hu hκ hm₀ hm' hm) b.z s (AccWord f G b true 7 (t.2.val%128) e) := by
  have body {b : Block ℓ c} {s : Row} (h : Invariant b f G x s)
      (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i) :
      Frame (hv.problem hu hκ hm₀ hm' hm) b.z s (AccWord f G b true 7 (t.2.val%128) e) := by
    obtain ⟨_,_,-,soft⟩ := h.softmax
    have pv := h.pv H hv.toTileShape he
    rw [ht] at pv
    exact ⟨b.hz,fun k hk => ⟨(h.scores.words hk).1,(h.scores.dot k hk).2⟩,
      fun k hk => hv.scaled_score ht hi hκ (h.scores.dot k hk).1,
      ⟨_,Softmax.TileMask hv.toTileShape b s.S,soft.center,fun k hk => (soft.p32 k hk).1⟩,
      soft.total,pv⟩
  induction hz : b.z generalizing b s with
  | zero =>
    obtain ⟨ho,hl,ha,hw,-⟩ := h.base hv hz
    have hbody := body h ht hi
    rw [hz] at hbody
    exact .first hbody ⟨ho,hl,ha,hw e he⟩
  | succ z ih =>
    obtain ⟨a,ha,s',rfl,h'⟩ := h.previous H hv hp (by omega)
    have hbody := body h ht hi
    rw [hz] at hbody
    exact .next (ih h' ht hi (Nat.succ.inj hz)) hbody (h'.next ha h H hp)
      (fun _ hw hf hu => h'.rescale ha h H hf hu he hw)

#print axioms Invariant.stream

end Lachesis.FA4.Out
