import Proofs.FA4.Output.Accumulator

/-! # One word of a tensor store in the lane's issued unit

The same record and event witnesses serve the P stores and the correction stores.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {n k : Nat} {p : Point} {t : Thread ℓ} {r : StepOut Loc}

theorem lane_write (H : History d f G) (hm : transferAt ℓ t p) (hld : laneStore p.pc = true)
    (hk : k < laneN p.pc) (hr : (runs t)[n]? = some r) (hp : f.pos t n = p) :
    let l := Loc.cell t.1 (t.2.val%128) (laneCol t.2 p.pc+k)
    ∃ i e w, (r.unit[0]?).bind (·[k]?) = some ⟨[l],.write .weak w⟩ ∧
      G.ev e = .unit i ⟨[l],.write .weak w⟩ ∧ Touch f G t p i e ∧
      G.asyncOp i = some .tcSt := by
  have rec₀ := H.matrix.matrix.record hr (.inr (hp.symm ▸ hm))
  rw [hp] at rec₀
  rcases rec₀ with ⟨h,-⟩ | ⟨-,⟨_,_,_,ho⟩,u,hu,-,hv⟩
  · exact (hm.not_multiply h).elim
  specialize hv k hk
  simp only [hld,↓reduceIte] at hv
  obtain ⟨w,hw⟩ := hv
  have hb : (r.unit[0]?).bind (·[k]?) = some
      ⟨[Loc.cell t.1 (t.2.val%128) (laneCol t.2 p.pc+k)],.write .weak w⟩ := by
    rw [hu]
    exact hw
  have own : ownAt runs t n 0 0 = some (.issue .tcSt) := by
    rw [ownAt,hr,Option.bind_some,ho,hld]
    rfl
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_write hr hb own
  have iss : G.asyncOp i = some .tcSt := by simp [Exec.asyncOp,hi]
  refine ⟨i,e,w,hb,he,⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,_,he,
    .inr ⟨hm,by simpa [laneIssue,hld] using iss,k,hk,?_⟩⟩,iss⟩
  simp only [hld,↓reduceIte]
  exact ⟨w,rfl⟩

/-- The row fixes the owner. In a single tensor store the column fixes
the index of the singleton unit write. -/
theorem same_lane (H : History d f G) {c j row col : Nat} {b : Block ℓ c}
    {op : LaneOp} {u : Thread ℓ} {p' : Point} {i w q y : E}
    (a : Move f G t i w b j op row col) (a' : Move f G u q y b j op row col)
    (tw : Touch f G t p i w) (ty : Touch f G u p' q y)
    (hw : G.Writes w) (hy : G.Writes y)
    (hl : G.In w (.cell c row col)) (hl' : G.In y (.cell c row col)) : w = y := by
  obtain rfl : t = u := Prod.ext (Fin.ext (a.cta.trans a'.cta.symm))
    (Fin.ext (by rw [a.owner,a'.owner]))
  obtain ⟨n,x,hn,hp,he⟩ := a.point
  have hr := List.getElem?_eq_getElem hn
  have rec₀ := H.matrix.matrix.record hr (.inr (hp.symm ▸ a.transfer))
  rw [hp] at rec₀
  rcases rec₀ with ⟨hm,-⟩ | ⟨-,⟨_,_,_,ho⟩,us,hu,hsize,ha⟩
  · exact (a.transfer.not_multiply hm).elim
  obtain rfl := a.point.same_event a'.point H.matrix.events.upTo hr hp
    (by rw [ho]; rfl : (runs t)[n].own[0]? = some [.issue (laneIssue (b.lane op j).pc)])
  refine H.matrix.events.unit_write_unique hr he ?_ tw.issued ty.issued
    ⟨hw,tw.not_reads hw⟩ ⟨hy,ty.not_reads hy⟩ hl hl'
  have pos {b₀ k : Nat} {z : Access Loc Nat .unit}
      (hz : ((runs t)[n].unit[b₀]?).bind (·[k]?) = some z)
      (h : Loc.cell c row col ∈ z.fp) : col = laneCol t.2 (b.lane op j).pc + k := by
    rw [hu] at hz
    cases b₀ with
    | succ => simp at hz
    | zero =>
      change us[k]? = some z at hz
      have e := ha k (hsize ▸ (List.getElem?_eq_some_iff.mp hz).1)
      split at e <;> obtain ⟨_,he'⟩ := e <;> rw [hz] at he' <;> cases he' <;>
        exact (Loc.cell.inj (List.mem_singleton.mp h)).2.2
  intro _ _ _ _ _ ha hb h₁ h₂ _ _ _ _
  exact Nat.add_left_cancel ((pos ha h₁).symm.trans (pos hb h₂))

#print axioms same_lane
#print axioms lane_write

end Lachesis.FA4.Out.History
