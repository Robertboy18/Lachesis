import Proofs.FA4.Output.Accumulator

/-! # Last writes to S

There are two consumers of an accumulator result. The next MMA reads C
when another reduction piece remains. Otherwise the lane reads the score.
An intervening pack could only come from a different phase or from a
later instruction in that very lane.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j k row col : Nat} {b b' : Block ℓ c}
  {t u : Thread ℓ} {i w q r : E} {p p' : Point}
  (H : History d f G)

include H

/-- For a cell shared by two matrix instructions, it suffices to put the
other matrix writers outside the interval. Allocator events enclose it. -/
theorem matrix_rf (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col))
    (hc : G.BaseCause w r)
    (outside : ∀ {v y x a}, Touch f G v a y x → G.Writes x → G.In x (.cell c row col) → x ≠ w →
      G.BaseCause x w ∨ G.BaseCause r x ∨ G.Dep r x) :
    G.rf w (.cell c row col) r := by
  have hne : w ≠ r := by rintro rfl; exact tw.not_reads hw hr
  obtain ⟨_,_,ew,-⟩ := tw.body
  obtain ⟨_,_,er,-⟩ := tr.body
  have hs := H.matrix.space_cell c row col
  refine H.matrix.admitted.rf_before_result hr hl' (by simp [Exec.IsInit,er])
    (by simp [Exec.IsNc,er]) hw hl (by simp [Exec.IsInit,ew]) hne
    (hc.on_cell hl hl' hs hne) ?_
  intro x hx lx hn ne
  rcases H.allocator.cell hn lx with span | ⟨_,_,_,tx⟩
  · cases span with
    | grant ht he =>
      obtain ⟨_,ht',_,hh⟩ := H.allocator.granted H.matrix tw hl
      cases ht.unique ht'
      exact .inl (hh he)
    | free ht he => exact .inr (.inl (H.allocator.finished H.matrix tr hl' ht he))
  rcases outside tx hx lx ne with h | h | h
  · exact .inl (h.on_cell lx hl hs ne)
  · exact .inr (.inl (h.on_cell hl' lx hs (by rintro rfl; exact tx.not_reads hx hr)))
  · exact .inr (.inr h)

private theorem lane_pipe (a : Move f G t i w b j .score row col)
    (a' : Move f G u q r b' k .pack row col)
    (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (hg : b.g = b'.g) (hp : b.phase ≤ b'.phase) : G.BaseCause w r := by
  have he : t = u := Prod.ext (Fin.ext (a.cta.trans a'.cta.symm))
    (Fin.ext (by rw [a.owner,a'.owner,hg]; rfl))
  subst u
  have lt : b.lane .score j < b'.lane .pack k := by
    change Point.Lt _ _
    rcases Block.phase_le hp with ht | ⟨ht,hz⟩
    · exact .inl (Nat.succ_lt_succ ht)
    refine .inr ⟨congrArg Nat.succ ht,?_⟩
    rcases hz.lt_or_eq with hz | hz
    · exact .inl hz
    have hj : j < 4 := a.valid.2.2.2
    refine .inr ⟨hz,?_⟩
    simp only [Block.lane,Lane.site,Lane.pc,hz]
    split_ifs <;> omega
  exact Exec.Pipe.toBase ⟨tw.body,tr.body,_,_,_,_,a.issue,a'.issue,
    a.point.po H.matrix.events.upTo a'.point lt,by rw [a.operand,a'.operand]; rfl⟩

/-- The read after reduction piece `j` takes its value from that piece.
The score case is selected by the reduction extent, independently of
which key block and pass the issuing warp is processing. -/
theorem score_rf (a : Acc f G t i w b false j)
    (next : Acc f G u q r b false (j+1) ∨
      j+1 = 8 ∧ ∃ k, Move f G u q r b k .score row col)
    (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col))
    (hcol : 128*b.g ≤ col ∧ col < 128*b.g+128) :
    G.rf w (.cell c row col) r := by
  refine H.matrix_rf tw tr hw hr hl hl' ?_ ?_
  · rcases next with ac | ⟨-,_,am⟩
    · exact a.pipe H.matrix ac tw tr (.inl hw) rfl (b.mul_lt false (Nat.lt_succ_self _))
    · exact ((am.published H.matrix a.engine).acc a tw.body rfl le_rfl).base tr.body tr.issued
  intro v y x a₀ tx hx lx ne
  obtain ⟨-,ho,hg⟩ := (dest_interval (isO := false) b.hg).mp hcol
  obtain ⟨-,-,b',hg',access⟩ := tx.cell lx
  rw [ho] at access
  have hg := hg.trans hg'.symm
  rcases access with ⟨k,ax⟩ | ⟨-,_,ax⟩ | ⟨k,op,hop,ax⟩
  · rcases Nat.lt_trichotomy b'.phase b.phase with hp | hp | hp
    · exact .inl (ax.pipe H.matrix a tx tw (.inl hx) hg.symm (Block.mul_before false hp))
    · obtain rfl := Block.phase_inj hg hp.symm
      rcases Nat.lt_trichotomy k j with hk | rfl | hk
      · exact .inl (ax.pipe H.matrix a tx tw (.inl hx) rfl (b.mul_lt false hk))
      · exact (ne ((ax.same H.matrix a tx tw lx hl).2 hx hw)).elim
      rcases next with ac | ⟨he,-⟩
      · rcases Nat.eq_or_lt_of_le (show j+1 ≤ k from hk) with rfl | hk'
        · exact .inr (.inr (ac.dep H.matrix ax tr tx hl' lx hr hx))
        · exact .inr (.inl (ac.pipe H.matrix ax tr tx (.inr hx) rfl (b.mul_lt false hk')))
      · have := ax.piece
        omega
    · right; left
      rcases next with ac | ⟨-,_,am⟩
      · exact ac.pipe H.matrix ax tr tx (.inr hx) hg (Block.mul_before false hp)
      · exact (am.before_qk H.matrix tr.body rfl ax hg hp).base tx.body tx.issued
  · have := ax.operand
    rw [tx.writes_none hx] at this
    contradiction
  · have eq : op = .pack := by
      have hv := ax.operand
      rw [tx.writes_none hx] at hv
      cases op <;> simp_all only [LaneOp.output,LaneOp.write,↓reduceIte,Bool.false_eq_true,
        reduceCtorEq]
    subst op
    rcases lt_or_ge b'.phase b.phase with hp | hp
    · exact .inl ((ax.before_qk H.matrix tx.body rfl a hg.symm hp).base tw.body tw.issued)
    · right; left
      rcases next with ac | ⟨-,_,am⟩
      · exact ((ax.published H.matrix ac.engine).acc ac tr.body hg hp).base tx.body tx.issued
      · exact H.lane_pipe am ax tr tx hg hp

#print axioms matrix_rf
#print axioms score_rf

end Lachesis.FA4.Out.History
