import Proofs.FA4.Output.History
import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Tile

/-! # The sources of shared operands

Input memory is disjoint from all global writes. A byte in the input
ring is owned by one box in one phase, with a unique issuing lane.
Earlier fills precede that box. Later fills follow the consuming MMA.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {l : Loc} {r w x i j : E} {p a u z : Nat} {b : Batch ℓ} {m : Matrix.Part}
  {t s : Thread ℓ} (H : History d f G)

include H

/-- Every global byte of a load comes from the launch. -/
theorem source (h : Input d G r) (hr : (G.fp r)[p]? = some l)
    (hl : ℓ.allocLoc 1 a = some l) :
    ∃ i, G.ev i = .init l (ℓ.init d l) ∧ G.Delivers i r p 8 (initByte ℓ d a) := by
  have hin : G.In r l := List.mem_of_getElem? hr
  obtain ⟨k,n,rfl⟩ := h.heap hin
  obtain ⟨_,_,_,he⟩ := h.ev
  obtain ⟨i,hi⟩ := H.matrix.admitted.wf.rf_total _ _ h.read (by simp [Exec.IsInit,he]) hin
  obtain ⟨hw,-,hi',-⟩ := H.matrix.admitted.wf.rf_wf _ _ _ hi
  have init : G.IsInit i := by
    by_contra hn
    have huse : Global.Touch d f G i := H.book.uses H.matrix.events hn hi'
    obtain rfl := Global.Touch.no_race H.matrix H.staging H.book.input.contract huse (.input h) hi' hin hw
    exact h.no_write hw
  obtain ⟨v,hv⟩ := h.initial H.matrix H.book.input.contract hin init hi'
  obtain ⟨l,y,hy⟩ := init
  simp only [Exec.In,Exec.fp,hy,List.mem_singleton] at hi'
  subst l
  have hy' : y = ℓ.init d (.heap k n) := H.matrix.events.initial_value hy
  simp only [Exec.wv,hy,hy'] at hv
  have bound : v < 256 := by
    simp only [KLaunch.init,Loc.init] at hv
    split at hv
    next w _ => cases hv; exact w.isLt
    contradiction
  refine ⟨i,hy.trans (by rw [hy']),.heap k n,0,hi,by rw [Exec.fp,hy]; rfl,hr,
    by rw [H.matrix.events.space]; rfl,?_⟩
  simp only [Exec.wv,hy,hy',hv,initByte,hl,Option.map_some,part_eight,pow_zero,Nat.div_one,
    Nat.mod_eq_of_lt bound]

private theorem same_box (h : Fill d f G t b u i w) (h' : Fill d f G t b u j x)
    (hl : G.In w l) (hl' : G.In x l) : w = x := by
  obtain rfl := h.single H.matrix H.staging h'.payload.point
  obtain ⟨m,r₀,hg,hp,hrec⟩ := H.staging.at_point h.occurs h.payload.point.reached
  change LoadBox ℓ d t.1 b.src.idx (b.base+16384*u) b.full r₀ at hrec
  obtain ⟨src,dst,fill,v,y,rfl,hperm,-⟩ := hrec
  have nd : (dst ++ fill).Nodup := hperm.nodup_iff.mpr
    (List.Nodup.map (fun a b h => by simpa [shared] using h) List.nodup_range)
  obtain ⟨n,o,hn,hq,hev⟩ := h.payload.point
  obtain rfl := f.inj hn (List.getElem?_eq_some_iff.mp hg).1 (hq.trans hp.symm)
  exact H.matrix.events.unit_write_unique hg hev (tileRec.unique nd) h.payload.issue.1
    h'.payload.issue.1 ⟨h.writes,h.no_read⟩ ⟨h'.writes,h'.no_read⟩ hl hl'

/-- The write seen by an operand is the fill of its batch, including
the case where that byte was clipped and the fill wrote a zero. -/
theorem stage_rf (h : Fill d f G t b u i w) (h' : Consume f G s b m z j r)
    (hw : G.In w l) (hr : G.In r l) (hread : G.Reads r) : G.rf w l r := by
  obtain ⟨hc,-⟩ := h.range.meet h'.inside hw hr
  have hc := Fin.ext hc
  have hne : w ≠ r := by rintro rfl; exact h'.read h.writes
  obtain ⟨_,_,hw',-⟩ := h.payload.body
  obtain ⟨_,_,hr',-⟩ := h'.payload.body
  refine Exec.rf_between H.matrix.admitted hread hr (by simp [Exec.IsInit,hr'])
    (by simp [Exec.IsNc,hr']) h.writes hw (by simp [Exec.IsInit,hw']) hne
    (h.before_mma H.matrix H.staging h' hc rfl le_rfl hne) ?_
  intro x wx hx hn ne
  have use : Touch d f G x := by
    have hh := H.book.uses H.matrix.events hn hx
    obtain ⟨n,hlo,_,rfl⟩ := h.range _ hw
    have := b.bounds
    simp only [shared,Cut.Uses] at hh
    split_ifs at hh <;> first | exact hh | omega
  cases use with
  | consume h₁ => exact (h₁.read wx).elim
  | drain h₁ => exact (h₁.read wx).elim
  | write h₁ =>
    obtain ⟨-,n,hlo,-,-,hhi⟩ := h.range.meet h₁.range hw hx
    have := b.bounds
    have := h₁.half
    unfold oBase at hhi
    omega
  | @fill t' b' u' y h₁ =>
    obtain ⟨hc',n,lo,hi,lo',hi'⟩ := h.range.meet h₁.range hw hx
    have hc' := Fin.ext hc'
    obtain ⟨-,hf,he,hs⟩ := Batch.overlap lo hi lo' hi'
    rcases Nat.lt_trichotomy b'.phase b.phase with hp | hp | hp
    · exact .inl (h₁.before_fill H.matrix H.staging h hc'.symm hf.symm hp ne)
    · obtain rfl := hs hp.symm
      obtain rfl := f.winner h.winner h₁.winner hc' (h.loader.trans h₁.loader.symm)
      obtain ⟨-,_,_,_,_,_⟩ := h.inside.meet h₁.inside hw hx
      obtain rfl : u = u' := by omega
      exact (ne (H.same_box h₁ h hx hw)).elim
    · exact .inr (h'.before_fill H.matrix h₁ (hc.symm.trans hc') he hp
        (by rintro rfl; exact h'.read wx))

#print axioms source
#print axioms stage_rf

end Lachesis.FA4.Out.History
