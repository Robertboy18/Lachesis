import Proofs.FA4.Matrix.Writers

/-!
# Every Tensor Memory read has a prior numeric write

For safety it suffices to exclude the initial contents and the grant. We can use any earlier write of the right cell. In particular the first multiply of a block suffices for later accumulating pieces. The first PV of a noninitial block can use a multiply of the preceding block even when a correction intervened.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p : Point} {c j row col : Nat} {b : Block ℓ c} {i e : E} {op : LaneOp}
  (H : Execution d f G)

private def Cover (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (e : E) (l : Loc) : Prop :=
  ∃ u p q x, Touch f G u p q x ∧ G.Writes x ∧ G.In x l ∧ G.BaseCause x e

include H

private theorem Acc.cover (h : Acc f G t i e b (output col) j)
    (hx : Touch f G t p i e) (hr : G.Reads e)
    (hrow : row < 128) (hcol : col < 512) (hg : b.g = half col) : Cover f G e (.cell c row col) := by
  obtain ⟨ho,hj⟩ := h.operand.resolve_left (hx.reads_some hr)
  have existsFirst : ∃ b' : Block ℓ c, b'.g = b.g ∧ b'.mul (output col) 0 < b.mul (output col) j := by
    rcases hj with hj | ⟨-,hz⟩
    · exact ⟨b,rfl,b.mul_zero _ hj⟩
    · let a : Block ℓ c := { b with z := b.z-1, hz := by have := b.hz; omega }
      have hprev : a.phase < b.phase := by unfold Block.phase a; simp only; omega
      exact ⟨a,rfl,Block.mul_before _ hprev⟩
  obtain ⟨a,hg',hp⟩ := existsFirst
  have hp' := H.matrix.required (.inl (h.engine.product a (output col)))
  have hv := prior_reached hp' h.point.reached hp
  obtain ⟨q,x,hy,ha,hw,hl⟩ := h.engine.writer H hv hrow hcol (hg'.trans hg) rfl
  obtain ⟨_,hi⟩ := h.issue
  obtain ⟨_,hq⟩ := ha.issue
  have hpo := ha.point.po H.events.upTo h.point hp
  refine ⟨_,_,_,_,hy,hw,hl,Exec.Pipe.toBase ⟨hy.body,hx.body,_,_,_,_,hq,hi,hpo,?_⟩⟩
  rw [ho,hy.writes_none hw,hg']
  simp [Exec.pipes]

private theorem Move.cover (h : Move f G t i e b j op row col)
    (hx : Touch f G t p i e) (hy : op.output = output col)
    (hrow : row < 128) (hcol : col < 512) (hg : b.g = half col) : Cover f G e (.cell c row col) := by
  obtain ⟨u,hu⟩ := H.engine h.cta
  have hv := h.published H hu
  obtain ⟨p',hr,hp,-⟩ := h.published H hu
  have hpri := H.matrix.required (.inl (hu.product b op.output))
  have hm := prior_reached hpri hr (hp 0 (by decide))
  obtain ⟨q,x,hx',ha,hw,hl⟩ := hu.writer H hm hrow hcol hg hy.symm
  exact ⟨_,_,_,_,hx',hw,hl,(hv.acc ha hx'.body rfl le_rfl).base hx.body hx.issued⟩

private theorem Feed.pack_reached (h : Feed f G t i e b j col) (ht : Soft b u) :
    f.reached u (b.lane .pack (j/2)) := by
  have hj := h.piece
  have hj' : j/2 < 4 := by omega
  have hpc := (b.valid_pack ht.group hj').2.1
  have hp := H.matrix.required (t := u) (.inr ⟨ht.pack hj',.inl hpc⟩)
  by_cases hlt : j < 6
  · have hq := b.after_mul (last := false) (j := j) (by simp)
    have ha := ht.give H h.engine h.point rfl le_rfl hq
    apply prior_reached hp ha.sent
    refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.lane,Lane.site,Lane.pc,Block.ready,Block.atKey]
    split_ifs <;> omega
  · have hq := b.after_mul (last := true) (j := j) (by omega)
    obtain ⟨_,hw,-⟩ := ht.giveLate H h.engine h.point rfl le_rfl hq
    apply prior_reached hp hw.sent
    refine Or.inr ⟨rfl,Or.inr ⟨rfl,?_⟩⟩
    simp only [Block.lane,Lane.site,Lane.pc,Block.warpP,warpPC,Block.atKey]
    split_ifs <;> omega

private theorem Feed.cover (h : Feed f G t i e b j col)
    (hx : Touch f G t p i e) (hrow : row < 128) : Cover f G e (.cell c row col) := by
  obtain ⟨u,hu,ht⟩ := H.of_cta t (128*b.g+row) (by have := b.hg; omega)
  have hs : Soft b u := ⟨by rw [hu]; exact h.engine.cta,by omega⟩
  have hp := h.pack_reached H hs
  have hj := h.piece
  have hc := h.cols
  obtain ⟨q,x,hx',ha,hw,hl⟩ :=
    hs.writer H (by omega : j/2 < 4) hp (by omega : u.2.val%128 = row) (col := col) (by omega) (by omega)
  exact ⟨_,_,_,_,hx',hw,hl,(ha.before_feed H hx'.body h rfl le_rfl).base hx.body hx.issued⟩

theorem Touch.cover (h : Touch f G t p i e) (hl : G.In e (.cell c row col)) (hr : G.Reads e) :
    ∃ u p q x, Touch f G u p q x ∧ G.Writes x ∧ G.In x (.cell c row col) ∧ x ≠ e ∧ G.Cause x e := by
  have hc : Cover f G e (.cell c row col) := by
    obtain ⟨hrow,hcol,b,hg,⟨_,ha⟩ | ⟨-,_,ha⟩ | ⟨_,_,hy,ha⟩⟩ := h.cell hl
    · exact ha.cover H h hr hrow hcol hg
    · exact ha.cover H h hrow
    · exact ha.cover H h hy hrow hcol hg
  obtain ⟨u,p',q,x,hw,hwr,hx,hb⟩ := hc
  have hne : x ≠ e := by
    rintro rfl
    exact h.reads_some hr (hw.writes_none hwr)
  exact ⟨_,_,_,_,hw,hwr,hx,hne,hb.on_cell hx hl (H.space_cell ..) hne⟩

end Lachesis.FA4.Matrix
