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

#print axioms lane_write

end Lachesis.FA4.Out.History
