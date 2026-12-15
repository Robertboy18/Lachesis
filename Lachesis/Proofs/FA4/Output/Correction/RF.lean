import Proofs.FA4.Output.Invariant

/-!
# Reading the O accumulator before correction

Only the PV products and the correction lane write an O cell. Between
PV pieces every correction access is outside the interval. After the
last piece the lane's read precedes any correction store of that cell.
This covers both the intermediate rescalings and the final drain.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j k row col : Nat} {b b' : Block ℓ c}
  {t u : Thread ℓ} {i w q r : E} {p p' : Point} {op : LaneOp}

theorem output_writer (m : Move f G t i w b j op row col)
    (tw : Touch f G t p i w) (hw : G.Writes w) (ho : op.output = true) :
    op = .rescaleSt := by
  have h := m.operand
  rw [tw.writes_none hw] at h
  cases op <;> simp [LaneOp.output,LaneOp.write] at h ho ⊢

variable (H : History d f G)
include H

/-- The row fixes the correction lane. At a fixed phase the column
fixes the transfer, whose load precedes its matching store. -/
theorem correction_pipe (a : Move f G t i w b j op row col)
    (x : Move f G u q r b' k .rescaleSt row col)
    (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (ho : op.output = true) (hg : b.g = b'.g) (hp : b.phase ≤ b'.phase)
    (hw : op.write = true → b.phase < b'.phase) : G.BaseCause w r := by
  have he : t = u := Prod.ext (Fin.ext (a.cta.trans x.cta.symm))
    (Fin.ext (by rw [a.owner,x.owner,ho]; rfl))
  subst u
  have lt : b.lane op j < b'.lane .rescaleSt k := by
    change Point.Lt _ _
    rcases hp.lt_or_eq with h|h
    · rcases Block.phase_lt h with ht | ⟨ht,hz⟩
      · exact .inl (Nat.succ_lt_succ ht)
      refine .inr ⟨congrArg Nat.succ ht,.inl ?_⟩
      cases op <;> simp only [Block.lane,Lane.site] <;> omega
    obtain rfl := Block.phase_inj hg h
    have hv := a.valid
    have hx := x.valid
    have eq : op = .rescaleLd := by
      cases op <;> simp [LaneOp.output,LaneOp.write,Lane.valid] at ho hw hv hx ⊢
      omega
    subst op
    have e : j = k := by
      have h₁ := a.cols
      have h₂ := x.cols
      simp [Lane.col,Lane.n] at h₁ h₂
      omega
    subst k
    exact .inr ⟨rfl,.inr ⟨rfl,by simp [Block.lane,Lane.site,Lane.pc]; split <;> omega⟩⟩
  refine Exec.Pipe.toBase ⟨tw.body,tr.body,_,_,_,_,a.issue,x.issue,
    a.point.po H.matrix.events.upTo x.point lt,?_⟩
  rw [a.operand,x.operand,LaneOp.issue]
  cases op.write <;> rfl

theorem pv_rf (a : Acc f G t i w b true j)
    (next : Acc f G u q r b true (j+1) ∨
      j = 7 ∧ ∃ k op, op.output = true ∧ Move f G u q r b k op row col)
    (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col))
    (hcol : baseCol true b.g ≤ col ∧ col < baseCol true b.g+128) :
    G.rf w (.cell c row col) r := by
  refine H.matrix_rf tw tr hw hr hl hl' ?_ ?_
  · rcases next with ac | ⟨-,_,op,ho,am⟩
    · exact a.pipe H.matrix ac tw tr (.inl hw) rfl (b.mul_lt true (Nat.lt_succ_self _))
    · have pub := am.published H.matrix a.engine
      rw [ho] at pub
      exact (pub.acc a tw.body rfl le_rfl).base tr.body tr.issued
  intro v y x a₀ tx hx lx ne
  obtain ⟨-,ho,hg⟩ := (dest_interval (isO := true) b.hg).mp hcol
  obtain ⟨-,-,b',hg',access⟩ := tx.cell lx
  rw [ho] at access
  have hg := hg.trans hg'.symm
  rcases access with ⟨k,ax⟩ | ⟨he,-⟩ | ⟨k,op,hop,ax⟩
  · rcases Nat.lt_trichotomy b'.phase b.phase with hp | hp | hp
    · exact .inl (ax.pipe H.matrix a tx tw (.inl hx) hg.symm (Block.mul_before true hp))
    · obtain rfl := Block.phase_inj hg hp.symm
      rcases Nat.lt_trichotomy k j with hk | rfl | hk
      · exact .inl (ax.pipe H.matrix a tx tw (.inl hx) rfl (b.mul_lt true hk))
      · exact (ne ((ax.same H.matrix a tx tw lx hl).2 hx hw)).elim
      rcases next with ac | ⟨he,-⟩
      · rcases Nat.eq_or_lt_of_le (show j+1 ≤ k from hk) with rfl | hk'
        · exact .inr (.inr (ac.dep H.matrix ax tr tx hl' lx hr hx))
        · exact .inr (.inl (ac.pipe H.matrix ax tr tx (.inr hx) rfl (b.mul_lt true hk')))
      · have := ax.piece
        omega
    · right; left
      rcases next with ac | ⟨-,_,_,hy,am⟩
      · exact ac.pipe H.matrix ax tr tx (.inr hx) hg (Block.mul_before true hp)
      · exact (am.before_pv H.matrix tr.body hy ax hg hp).base tx.body tx.issued
  · contradiction
  · obtain rfl := output_writer ax tx hx hop
    rcases lt_or_ge b'.phase b.phase with hp | hp
    · exact .inl ((ax.before_pv H.matrix tx.body rfl a hg.symm hp).base tw.body tw.issued)
    right; left
    rcases next with ac | ⟨-,_,_,hy,am⟩
    · exact ((ax.published H.matrix ac.engine).acc ac tr.body hg hp).base tx.body tx.issued
    · exact H.correction_pipe am ax tr tx hy hg hp (fun h =>
        (tr.reads_some hr (by rw [am.operand,h]; rfl)).elim)

#print axioms pv_rf

end Lachesis.FA4.Out.History
