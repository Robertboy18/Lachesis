import Proofs.FA4.Output.Block.Pivot

/-!
# Advancing one visit and composing a stream

The actual factor is used by both PV and the denominator. At the
first retained key both previous quantities vanish. Only then can
we reset the mathematical reference without charging a rescale.
-/

namespace Lachesis.FA4.Out.Online

open Lachesis.Float (f32)
open Softmax (Mask Pair single)

variable {a : Column} {z o : Nat} {s : Row} {W : Nat → Prop} {X p : Nat → Nat}

theorem Frame.weights (h : Frame a z s W) (pivot : Pivot a z s)
    (mask : Mask a.n (a.start z) s.S X)
    (pairs : ∀ k < 64, Softmax.Pair a.scale X s.offset k (s.P32 (2*k)) (s.P32 (2*k+1)))
    (hc : ∀ k < 128, ∃ y, (AluOp.fcvt (.flt f32) a.fmt 2 1 .rn false false false).gives
      [s.P32 (2*(k/2)+1),s.P32 (2*(k/2))] y ∧ p k = bits y (16*(k%2)) 16) :
    (∀ k < 128, s.P32 k < 2^32 ∧ (f32.ex false (s.P32 k)).fin = true ∧
       0 ≤ val f32 (s.P32 k) ∧ val f32 (s.P32 k) ≤ 257) ∧
    (∀ k < 128, Numerics.Operand a.fmt (p k) ∧ 0 ≤ val a.fmt (p k) ∧
       (val a.fmt (p k) ≠ 0 → a.start z+k < a.n)) ∧
    Probabilities a.precision a.n (a.start z) a.score (a.scaled s.m) a.κ
       (fun k => val f32 (s.P32 k)) (fun k => val a.fmt (p k)) := by
  have hw (k) (hk : k < 128) : s.P32 k < 2^32 := by
    have hb := (pairs (k/2) (by omega)).width
    rcases Nat.mod_two_eq_zero_or_one k with he|he
    · simpa only [show 2*(k/2) = k by omega] using hb.1
    · simpa only [show 2*(k/2)+1 = k by omega] using hb.2
  have h₀ (k) (hk : k < 128) := Softmax.probability (P := s.P32)
    (s := a.score (a.start z+k)) (r := a.scaled s.m)
    a.width a.positive mask pairs (fun k hk => ⟨(h.words k hk).1,(h.words k hk).2.1⟩)
    pivot.bias a.budget.1 a.budget.2 pivot.bounded hk
    (fun hj => ⟨(h.scores k hk hj).1,(h.scores k hk hj).2,pivot.gap k hk hj⟩)
  have h₁ (k) (hk : k < 128) := Converted.probability (f:=a.fmt) (δ:=a.precision) (P:=s.P32) (j:=k) a.rounding (hc k hk)
    (h₀ k hk).1 (h₀ k hk).2.1 (h₀ k hk).2.2.1
  have h₂ k (hk : k < 128) (ht : ¬a.start z+k < a.n) : s.P32 k = 0 ∧ val a.fmt (p k) = 0 := by
    have hs := (h₀ k hk).2.2.2
    rw [ite_eq_right ht] at hs
    exact ⟨hs,(h₁ k hk).2.2.2 hs⟩
  refine ⟨fun k hk => ⟨hw k hk,(h₀ k hk).1,(h₀ k hk).2.1,(h₀ k hk).2.2.1⟩,fun k hk =>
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

theorem Frame.advance (h : Frame a z s W)
    (prev : Boundary a z (a.start z+128) s.old s.prev o)
    (carry : (f32.ex false s.factor).fin = true → val f32 s.factor ≤ 1 →
      (s.factor = 0x3f800000 ∧ s.O a.e = o) ∨ (single .mul).gives [o,s.factor] (s.O a.e)) :
    ∃ w, W w ∧ Boundary a (z+1) (a.start z) s.m s.sum w := by
  have first (hz : z = 0) : a.n ≤ a.start z + 128 := by
    have := a.cover; have := h.index
    unfold Column.start; omega
  obtain ⟨X,mask,center,pairs⟩ := h.soft
  have pivot := h.pivot mask center prev first
  obtain ⟨p,hcv,hpv⟩ := h.product
  obtain ⟨hP,hp,prob⟩ := h.weights pivot mask pairs hcv
  obtain ⟨ha,hal,hau⟩ := pivot.factor
  let r := if a.start z+128 < a.n then a.scaled s.old else a.scaled s.m
  have earlier : Steps a.precision a.n a.score (fun j => val a.fmt (a.V j)) a.κ a.M
      z (a.start z+128) r (val f32 s.prev) (val f32 o) ∧
      (Move (a.scaled s.m-r) (val f32 s.factor) ∨
        a.scaled s.m = r ∧ val f32 s.prev = 0 ∧ val f32 o = 0) := by
    unfold r
    split
    next ht => exact ⟨(prev.active ht).2,.inl (pivot.move ht)⟩
    next ht =>
      obtain ⟨-,hl,ho⟩ := prev.empty (le_of_not_gt ht)
      rw [hl,ho]
      exact ⟨.empty (le_of_not_gt ht) _,.inr ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨hl,w,hw,hf,steps,zero⟩ := Steps.block (V:=a.V) earlier.1 (h.index.trans_le a.count)
    a.budget.1 a.budget.2 a.nonneg a.magnitude.2 a.format a.operand a.bound prev.denominator
    (fun hz => (prev.empty (first hz)).2.1) prev.numerator ha hal hau earlier.2
    (carry ha hau) h.sum hP hp prob
  refine ⟨w,hpv w hw,hl,hf,fun ht => ⟨pivot.active ht,steps⟩,fun ht => ?_⟩
  obtain ⟨-,hl',ho'⟩ := prev.empty (by omega)
  exact ⟨pivot.empty ht,zero ht hl' ho'⟩

theorem Stream.eval (h : Stream a z s W) :
    ∃ w, W w ∧ Boundary a (z+1) (a.start z) s.m s.sum w := by
  induction h with
  | @first s W body init =>
    obtain ⟨ho,hp,ha,hw⟩ := init
    refine body.advance (o:=0) ?_ (fun _ _ => .inl ⟨ha,hw⟩)
    rw [ho,hp]
    have hb : a.n ≤ a.start 0+128 := by
      have := a.cover; have := body.index; unfold Column.start; omega
    exact ⟨rfl,rfl,fun h => (h.not_ge hb).elim,fun _ => ⟨rfl,Float.f32_zero,Float.f32_zero⟩⟩
  | @next z s t U W _ body link carry ih =>
    obtain ⟨u,hu,hprev⟩ := ih
    refine body.advance ?_ (carry u hu)
    rw [link.1,link.2,show a.start (z+1)+128 = a.start z by
      have := body.index; unfold Column.start; omega]
    exact hprev

#print axioms Frame.advance
#print axioms Stream.eval

end Lachesis.FA4.Out.Online
