import Proofs.FA4.Output.Block.Weights

/-!
# What the saved word represents

Peak.maximum identifies the actual maximum fed to the threshold.
Invariant.maximum identifies the saved word as an actual score.
Here we bound its distance from every previous score and give a
direct estimate of P32 relative to that saved word.
-/

namespace Lachesis.FA4.Out.Invariant

open Lachesis.Front
open Lachesis.Float (f32)
open Lachesis.FA4.Matrix (Block)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile k w : Nat} {a b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ : ℝ}
  (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
  (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
  (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
  (hu : κ ≤ 2^10)
  (hκ : ∀ j < seqK ℓ, scale ℓ*size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)

include h H hv hp ht hi hu hκ

theorem gap (ha : a.tile = b.tile) (hg : a.g = b.g) (hz : a.z ≤ b.z)
    (hk : k < 128) (hj : 128*(keys ℓ-1-a.z)+k < seqK ℓ)
    (hw : scoreBits d a (t.2.val%128) k 8 = some w) :
    scale ℓ * val f32 w - scale ℓ * val f32 s.m ≤ 8.0001 := by
  induction he : b.z using Nat.strong_induction_on generalizing b s with
  | h z ih =>
    obtain ⟨-,move,hl,-⟩ := h.centered H hv hp ht hi hu hκ
    rcases hz.lt_or_eq with hz|hz
    · have hn : b.z ≠ 0 := by omega
      rw [ite_eq_right hn] at move
      have hd := (Online.Transport.one.prepend move).dist
      rw [add_zero] at hd
      obtain ⟨b',ha',s',rfl,h'⟩ := h.previous H hv hp hn
      rw [(h'.next ha' h H hp).1] at hd
      have hu' : b'.z < z := by rw [← he]; exact Nat.lt_succ_self _
      have hb' : a.z ≤ b'.z := Nat.le_of_lt_succ hz
      have hprev := ih b'.z hu' h' ht hi ha hg hb' rfl
      linarith only [hprev,hd]
    · obtain rfl := Block.phase_inj hg (by simp only [Block.phase,ha,hz])
      rw [Option.some.inj (hw.symm.trans (h.scores.dot k hk).1)]
      exact hl k hk hj


theorem p32_error (hk : k < 128) (hj : 128*(keys ℓ-1-b.z)+k < seqK ℓ) :
    let w := (2:ℝ)^(scale ℓ * (val f32 (s.S k)-val f32 s.m))
    (f32.ex false (s.P32 k)).fin = true ∧ 0 ≤ val f32 (s.P32 k) ∧
      |val f32 (s.P32 k)-w| ≤ (0.000106+0.0000035*κ)*w + 1/2^50 := by
  obtain ⟨_,_,-,soft⟩ := h.softmax
  obtain ⟨-,-,hg,hr,hn⟩ := h.centered H hv hp ht hi hu hκ
  have he := hv.scaled_score ht hi hκ (h.scores.dot k hk).1 hj
  have hκ' := hv.budget hκ
  obtain ⟨hf,hp,-,hx⟩ := Softmax.probability (b := b) (P := s.P32)
    (s := scale ℓ * val f32 (s.S k)) hv (fun j hj => (soft.p32 j hj).1)
    (fun _ => h.scores.words) hn hκ' hu hr hk
    (fun _ => ⟨he.1,by rw [sub_self,abs_zero]; positivity,hg k hk hj⟩)
  rw [ite_eq_left hj] at hx
  obtain ⟨x,hx,hs,hp'⟩ := hx
  refine ⟨hf,hp,?_⟩
  simpa only [one_mul,sub_zero,mul_sub] using Online.Transport.one.weight hκ' hu hx hs hp'

#print axioms gap
#print axioms p32_error

end Lachesis.FA4.Out.Invariant
