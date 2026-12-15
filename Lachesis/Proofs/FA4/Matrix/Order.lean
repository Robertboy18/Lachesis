import Proofs.FA4.Matrix.PassO

/-!
# Ordering conflicting Tensor Memory accesses

At a fixed cell and on the issuing thread, PTX pipelines operations on the same accumulator, and also a P read before a later S write. In a single lane PTX pipelines any pair with a store. The remaining cases use the publication and release paths of the half-tile.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Exec (pipes)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {p r : Point} {c j k row col : Nat} {b b' : Block ℓ c} {i e x q : E}
  {op op' : LaneOp} {isO : Bool}
  (H : Execution d f G)

include H

theorem Execution.space_cell (c row col : Nat) : G.space (.cell c row col) = .tmem := by
  obtain ⟨_,_,_,_,_,_,_,hs,-⟩ := H.events
  rw [hs]
  rfl

private theorem serial_pipe {a a' : AsyncOp} (hx : Touch f G t p i e) (hy : Touch f G t r q x)
    (hne : ¬G.SameUnit e x) (hi : G.Issued e i a) (hq : G.Issued x q a')
    (hf : pipes (a,G.operand? e) (a',G.operand? x)) (hb : pipes (a',G.operand? x) (a,G.operand? e)) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases H.serial hx hy with rfl | hp | hp
  · exact (hne ⟨i,hx.issued,hy.issued⟩).elim
  · exact .inl (Exec.Pipe.toBase ⟨hx.body,hy.body,i,q,a,a',hi,hq,hp,hf⟩)
  · exact .inr (Exec.Pipe.toBase ⟨hy.body,hx.body,q,i,a',a,hq,hi,hp,hb⟩)

private theorem accumulators (hx : Touch f G t p i e) (hy : Touch f G u r q x)
    (hne : ¬G.SameUnit e x) (hw : G.operand? e = none) (hg : b.g = b'.g)
    (ha : Acc f G t i e b isO j) (hb : Acc f G u q x b' isO k) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  obtain rfl := ha.engine.eq hb.engine
  obtain ⟨_,hi⟩ := ha.issue
  obtain ⟨_,hq⟩ := hb.issue
  apply serial_pipe H hx hy hne hi hq
  all_goals rcases hb.operand with ho | ⟨ho,-⟩ <;> simp [pipes,hw,ho,hg]

private theorem lanes (hx : Touch f G t p i e) (hy : Touch f G u r q x)
    (hne : ¬G.SameUnit e x) (hw : G.operand? e = none) (hg : b.g = b'.g)
    (ha : Move f G t i e b j op row col) (hb : Move f G u q x b' k op' row col)
    (hs : op.output = op'.output) : G.BaseCause e x ∨ G.BaseCause x e := by
  have eq : t = u := Prod.ext (Fin.ext (ha.cta.trans hb.cta.symm))
    (Fin.ext (by rw [ha.owner,hb.owner,hg,hs]))
  subst u
  have hwr : op.write = true := by
    have ho := ha.operand
    rw [hw] at ho
    split at ho
    · assumption
    · contradiction
  apply serial_pipe H hx hy hne ha.issue hb.issue
  all_goals rw [ha.operand,hb.operand,LaneOp.issue,LaneOp.issue,hwr]; cases op'.write <;> rfl

private theorem acc_lane (hx : Touch f G t p i e) (hy : Touch f G u r q x) (hg : b.g = b'.g)
    (ha : Acc f G t i e b op.output j) (hb : Move f G u q x b' k op row col) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases le_or_gt b.phase b'.phase with hn | hn
  · exact .inl (((hb.published H ha.engine).acc ha hx.body hg hn).base hy.body hy.issued)
  · right
    cases ho : op.output with
    | false =>
      rw [ho] at ha
      exact (hb.before_qk H hy.body ho ha hg.symm hn).base hx.body hx.issued
    | true =>
      rw [ho] at ha
      exact (hb.before_pv H hy.body ho ha hg.symm hn).base hx.body hx.issued

private theorem acc_feed (hx : Touch f G t p i e) (hy : Touch f G u r q x)
    (hw : G.operand? e = none) (hg : b.g = b'.g)
    (ha : Acc f G t i e b false j) (hb : Feed f G u q x b' k col) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases le_or_gt b.phase b'.phase with hn | hn
  · exact .inl ((ha.before_feed H hx.body hb hg hn).base hy.body hy.issued)
  · obtain rfl := ha.engine.eq hb.engine
    have hp := hb.point.po H.events.upTo ha.point (Block.pv_qk hb.piece hg.symm hn)
    obtain ⟨_,hi⟩ := ha.issue
    exact .inr (Exec.Pipe.toBase ⟨hy.body,hx.body,_,_,_,_,hb.issue,hi,hp,by rw [hb.operand,hw]; rfl⟩)

private theorem pack_feed (hx : Touch f G t p i e) (hy : Touch f G u r q x)
    (hg : b.g = b'.g) (ha : Move f G t i e b j .pack row col) (hb : Feed f G u q x b' k col) :
    G.BaseCause e x ∨ G.BaseCause x e := by
  rcases le_or_gt b.phase b'.phase with hn | hn
  · exact .inl ((ha.before_feed H hx.body hb hg hn).base hy.body hy.issued)
  · exact .inr (((ha.published H hb.engine).feed hb hy.body hg.symm hn).base hx.body hx.issued)

theorem Touch.order (hx : Touch f G t p i e) (hy : Touch f G u r q x)
    (hl : G.In e (.cell c row col)) (hl' : G.In x (.cell c row col))
    (hwr : G.Writes e) (hne : e ≠ x) (hd : ¬G.SameUnit e x) :
    G.Cause e x ∨ G.Cause x e := by
  have hs := H.space_cell c row col
  suffices G.BaseCause e x ∨ G.BaseCause x e from
    this.imp (fun h => h.on_cell hl hl' hs hne) (fun h => h.on_cell hl' hl hs hne.symm)
  obtain ⟨-,-,a,hg,ha⟩ := hx.cell hl
  obtain ⟨-,-,b,hg',hb⟩ := hy.cell hl'
  have hg := hg.trans hg'.symm
  have hw := hx.writes_none hwr
  rcases ha with ⟨j,ha⟩ | ⟨-,_,ha⟩ | ⟨j,op,h1,ha⟩
  · rcases hb with ⟨k,hb⟩ | ⟨h2,k,hb⟩ | ⟨k,op,h2,hb⟩
    · exact accumulators H hx hy hd hw hg ha hb
    · rw [h2] at ha
      exact acc_feed H hx hy hw hg ha hb
    · rw [← h2] at ha
      exact acc_lane H hx hy hg ha hb
  · exact nomatch hw.symm.trans ha.operand
  · rcases hb with ⟨k,hb⟩ | ⟨h2,k,hb⟩ | ⟨k,op',h2,hb⟩
    · rw [← h1] at hb
      exact (acc_lane H hy hx hg.symm hb ha).symm
    · have hh := h1.trans h2
      have ho := ha.operand
      have he : op = .pack := by
        cases op <;> simp [LaneOp.output,LaneOp.write,hw] at hh ho ⊢
      subst op
      exact pack_feed H hx hy hg ha hb
    · exact lanes H hx hy hd hw hg ha hb (h1.trans h2.symm)

end Lachesis.FA4.Matrix
