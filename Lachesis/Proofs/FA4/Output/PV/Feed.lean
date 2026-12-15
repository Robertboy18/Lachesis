import Proofs.FA4.Output.PV.Pack
import Proofs.FA4.Output.Tensor

/-! # The P store that feeds a product

At a fixed cell the current pack follows all QK writes of the phase,
and each later QK or pack follows the PV read. The pass through the
warp barrier for the last store is covered by `Move.before_feed`.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j k row col : Nat} {b b' : Block ℓ c} {t u : Thread ℓ}
  {p p' : Point} {i w q r : E} (H : History d f G)

include H

private theorem earlier_pack (a : Move f G t i w b j .pack row col)
    (x : Move f G u q r b' k .pack row col)
    (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (hg : b.g = b'.g) (hp : b.phase < b'.phase) : G.BaseCause w r := by
  obtain rfl : t = u := Prod.ext (Fin.ext (a.cta.trans x.cta.symm))
    (Fin.ext (by rw [a.owner,x.owner,hg]))
  have lt : b.lane .pack j < b'.lane .pack k := by
    rcases Block.phase_lt hp with ht | ⟨ht,hz⟩
    · exact .inl (Nat.succ_lt_succ ht)
    exact .inr ⟨congrArg Nat.succ ht,.inl hz⟩
  exact Exec.Pipe.toBase ⟨tw.body,tr.body,_,_,_,_,a.issue,x.issue,
    a.point.po H.matrix.events.upTo x.point lt,by rw [a.operand,x.operand]; rfl⟩

theorem pack_rf (a : Move f G t i w b j .pack row col) (feed : Feed f G u q r b k col)
    (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col)) :
    G.rf w (.cell c row col) r := by
  refine H.matrix_rf tw tr hw hr hl hl'
    ((a.before_feed H.matrix tw.body feed rfl le_rfl).base tr.body tr.issued) ?_
  intro v y x a₀ tx hx lx ne
  obtain ⟨-,ho,hg⟩ := (dest_interval (isO := false) b.hg).mp (by
    have := feed.piece
    have := feed.cols
    simp only [baseCol,Bool.false_eq_true,↓reduceIte]
    omega : baseCol false b.g ≤ col ∧ col < baseCol false b.g+128)
  obtain ⟨-,-,b',hg',access⟩ := tx.cell lx
  rw [ho] at access
  have hg := hg.trans hg'.symm
  rcases access with ⟨l,ax⟩ | ⟨-,_,ax⟩ | ⟨l,op,hop,ax⟩
  · rcases le_or_gt b'.phase b.phase with hp | hp
    · exact .inl (((a.published H.matrix ax.engine).acc ax tx.body hg.symm hp).base tw.body tw.issued)
    obtain rfl := feed.engine.eq ax.engine
    have po := feed.point.po H.matrix.events.upTo ax.point (Block.pv_qk feed.piece hg hp)
    obtain ⟨_,hi⟩ := ax.issue
    exact .inr (.inl (Exec.Pipe.toBase ⟨tr.body,tx.body,_,_,_,_,feed.issue,hi,po,by
      rw [feed.operand,tx.writes_none hx]; rfl⟩))
  · exact nomatch (tx.writes_none hx).symm.trans ax.operand
  · have he : op = .pack := by
      have hv := ax.operand
      rw [tx.writes_none hx] at hv
      cases op <;> simp [LaneOp.output,LaneOp.write] at hop hv ⊢
    subst op
    rcases lt_trichotomy b'.phase b.phase with hp | hp | hp
    · exact .inl (H.earlier_pack ax a tx tw hg.symm hp)
    · obtain rfl := Block.phase_inj hg hp.symm
      have he : l = j := by
        have hj := a.cols
        have hl := ax.cols
        simp [Lane.col,Lane.n] at hj hl
        omega
      subst l
      exact (ne (H.same_lane ax a tx tw hx hw lx hl)).elim
    · exact .inr (.inl (((ax.published H.matrix feed.engine).feed feed tr.body hg hp).base
        tx.body tx.issued))

#print axioms pack_rf

end Lachesis.FA4.Out.History
