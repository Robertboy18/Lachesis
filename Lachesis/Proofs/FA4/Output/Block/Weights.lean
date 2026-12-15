import Proofs.FA4.Output.Block.Exponent
import Proofs.FA4.Output.Block.Score
import Proofs.FA4.Output.Row.Block

/-!
# The two probability operands of a computed block

The sum uses the single-precision input to each conversion. PV uses
the half that same conversion produced. The only V coordinates needed
for the column magnitude estimate are active keys.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f32 f16)
open Lachesis.FA4.Matrix (Block)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i tile : Nat} {b : Block ℓ c} {t : Thread ℓ} {x : ThreadTape d runs t}
  {s : Row} {rows : List Cut.Row} {κ : ℝ} {p : Nat → Nat}

theorem Invariant.previous (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows) (hz : b.z ≠ 0) :
    ∃ (a : Block ℓ c) (ha : a.z+1 < keys ℓ) (s' : Row),
      a.next ha = b ∧ Invariant a f G x s' := by
  let a : Block ℓ c := {b with z := b.z-1, hz := by have := b.hz; omega}
  have ha : a.z+1 < keys ℓ := by dsimp only [a]; have := b.hz; omega
  have hb : a.next ha = b := by simp [Block.next,a,Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
  obtain ⟨s',h'⟩ := H.invariant hv hp (show Matrix.Soft a t from ⟨h.lane.cta,h.lane.group⟩)
  exact ⟨a,ha,s',hb,h'⟩

theorem Invariant.centered (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ) :
    let r := scale ℓ*val f32 s.m
    (f32.ex false s.factor).fin = true ∧
    Online.Move (r - (if b.z = 0 then r else scale ℓ*val f32 s.old)) (val f32 s.factor) ∧
    (∀ k < 128, 128*(keys ℓ-1-b.z)+k < seqK ℓ → scale ℓ*val f32 (s.S k)-r ≤ 8.0001) ∧
    |r| ≤ κ ∧ s.offset < 2^32 ∧ (f32.ex false s.offset).fin = true ∧
      |val f32 s.offset+r| ≤ κ/2^24+1/2^150 := by
  obtain ⟨_,_,-,soft⟩ := h.softmax
  have ho (hz : b.z ≠ 0) : s.old < 2^32 ∧ (f32.ex false s.old).fin = true ∧
      |val f32 s.old| ≤ 8*2^36 ∧ |scale ℓ*val f32 s.old| ≤ 2^10 := by
    obtain ⟨a,ha,s',rfl,h'⟩ := h.previous H hv hp hz
    obtain ⟨hw,hf,hm,hr,-⟩ := h'.reference H hv hp ht hi hκ
    rw [(h'.next ha h H hp).1]
    exact ⟨hw,hf,hm,hr.trans hu⟩
  obtain ⟨-,hf,-,hr,-⟩ := h.reference H hv hp ht hi hκ
  have he k (hk : k < 128) := hv.scaled_score ht hi hκ (h.scores.dot k hk).1
  obtain ⟨ha,hg,hx⟩ := soft.center.move hv
    (fun k hk => ⟨(h.scores.words hk).1,(h.scores.dot k hk).2⟩)
    (fun k hk hl => (he k hk hl).1.trans hu) ho
  have hn := soft.center.bias hv (fun _ => h.scores.words)
    (fun hz => ⟨(ho hz).1,(ho hz).2.1⟩) hf hr hu
  exact ⟨ha,hg,hx,hr,hn⟩

theorem Invariant.weights (h : Invariant b f G x s) (H : History d f G) (hv : TileInputs ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (ht : work ℓ c b.tile = tile) (hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = i)
    (hu : κ ≤ 2^10)
    (hκ : ∀ j < seqK ℓ, scale ℓ*size ℓ d i j (head ℓ tile) (batch ℓ tile) ≤ κ)
    (hc : ∀ k < 128, ∃ y, Softmax.convert.gives [s.P32 (2*(k/2)+1),s.P32 (2*(k/2))] y ∧
      p k = y / 2^(16*(k%2)) % 2^16) :
    let r := scale ℓ*val f32 s.m
    let start := 128*(keys ℓ-1-b.z)
    (f32.ex false s.factor).fin = true ∧
    Online.Move (r - (if b.z = 0 then r else scale ℓ*val f32 s.old)) (val f32 s.factor) ∧
    (∀ k < 128, s.P32 k < 2^32 ∧ (f32.ex false (s.P32 k)).fin = true ∧
      0 ≤ val f32 (s.P32 k) ∧ val f32 (s.P32 k) ≤ 257) ∧
    (∀ k < 128, (f16.ex false (p k)).fin = true ∧ 0 ≤ val f16 (p k) ∧
      (val f16 (p k) ≠ 0 → start+k < seqK ℓ)) ∧
    Online.Probabilities (seqK ℓ) start
      (fun j => scale ℓ*score ℓ d i j (head ℓ tile) (batch ℓ tile)) r κ
      (fun k => val f32 (s.P32 k)) (fun k => val f16 (p k)) := by
  intro r start
  obtain ⟨_,_,-,soft⟩ := h.softmax
  obtain ⟨ha,hg,hx,hr,hn⟩ := h.centered H hv hp ht hi hu hκ
  have he k (hk : k < 128) := hv.scaled_score ht hi hκ (h.scores.dot k hk).1
  have h₀ (k) (hk : k < 128) := Softmax.probability (b := b) (P := s.P32)
    (s := scale ℓ * score ℓ d i (start+k) (head ℓ tile) (batch ℓ tile))
    hv (fun j hj => (soft.p32 j hj).1) (fun _ => h.scores.words) hn
    (hv.budget hκ) hu hr hk (fun hl => ⟨(he k hk hl).1,(he k hk hl).2,hx k hk hl⟩)
  have h₁ (k) (hk : k < 128) := Softmax.half_probability (hc k hk) (h₀ k hk).1
    (h₀ k hk).2.1 (h₀ k hk).2.2.1
  have h₂ k (hk : k < 128) (ht : ¬start+k < seqK ℓ) : s.P32 k = 0 ∧ val f16 (p k) = 0 := by
    have hs := (h₀ k hk).2.2.2
    rw [ite_eq_right ht] at hs
    exact ⟨hs,(h₁ k hk).2.2.2 hs⟩
  refine ⟨ha,hg,fun k hk =>
    ⟨h.p32_lt hk,(h₀ k hk).1,(h₀ k hk).2.1,(h₀ k hk).2.2.1⟩,fun k hk =>
    ⟨(h₁ k hk).1,(h₁ k hk).2.1,fun hv => Classical.byContradiction fun ht => hv (h₂ k hk ht).2⟩,
    fun k hk => (h₀ k hk).2.1,?_,fun k hk => (h₁ k hk).2.2.1⟩
  intro k hk
  split
  next hlt =>
    have hs := (h₀ k hk).2.2.2
    rw [ite_eq_left hlt] at hs
    exact hs
  next hn =>
    obtain ⟨hs,hp⟩ := h₂ k hk hn
    rw [hs]
    exact ⟨Float.f32_zero,hp⟩

#print axioms Invariant.weights

end Lachesis.FA4.Out
