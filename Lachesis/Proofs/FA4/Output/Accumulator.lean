import Proofs.FA4.Output.History
import Proofs.Kit.Value.Writer

/-! # Ordering accumulator accesses at the same cell

The elected lane issues a block's products in increasing reduction order.
The read and the write of a single accumulating product have a dependency
in the model. They require no order between them in the pipeline.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j k : Nat} {b b' : Block ℓ c} {isO : Bool} {i w q x : E} {t u : Thread ℓ}
  {p p' : Point} {l : Loc}

theorem Block.phase_inj (hg : b.g = b'.g) (h : b.phase = b'.phase) : b = b' := by
  have h₁ := Block.phase_le h.le
  have h₂ := Block.phase_le h.ge
  have ht : b.tile = b'.tile := by omega
  have hz : b.z = b'.z := by omega
  cases b
  cases b'
  congr

theorem Block.mul_lt (b : Block ℓ c) (isO : Bool) (hj : j < k) : b.mul isO j < b.mul isO k := by
  change Point.Lt _ _
  refine .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  cases isO <;> simp only [mul,Part.site,Part.pc,Part.code,Bool.false_eq_true,↓reduceIte] <;>
    split_ifs <;> omega

theorem Engine.mul (h : Engine f c t) (b : Block ℓ c) (isO : Bool) (hj : j < 8) :
    multiplyAt ℓ t (f.wins t) (b.mul isO j) :=
  ⟨by rw [h.cta]; exact b.ht,h.warp,h.wins,b.valid_product _ hj⟩

theorem Touch.write (h : Touch f G t p i w) (hw : G.Writes w) :
    ∃ fp n, G.ev w = .unit i ⟨fp,.write .weak n⟩ := by
  obtain ⟨a,he,h⟩ := h.2
  rcases h with ⟨-,-,⟨_,_,_,-,rfl⟩ | ⟨_,rfl⟩⟩ | ⟨-,-,_, -, h⟩
  · simp [Exec.Writes,Exec.acc?,he,Op.writes] at hw
  · exact ⟨_,_,he⟩
  · split at h <;> obtain ⟨_,rfl⟩ := h
    · exact ⟨_,_,he⟩
    · simp [Exec.Writes,Exec.acc?,he,Op.writes] at hw

theorem Touch.not_reads (h : Touch f G t p i w) (hw : G.Writes w) : ¬G.Reads w :=
  fun hr => h.reads_some hr (h.writes_none hw)

variable (H : Execution d f G)
include H

theorem Execution.multiply {n : Nat} {r : StepOut Loc} (ht : multiplyAt ℓ t (f.wins t) p)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = p) :
    (product (keys ℓ) p).Record (reads t.1 (product (keys ℓ) p)) (dest t.1 (product (keys ℓ) p)) r := by
  subst p
  rcases H.matrix.record hr (.inl ht) with ⟨-,h⟩ | ⟨h,-⟩
  · exact h
  · exact (h.not_multiply ht).elim

/-- All accesses identified at the same piece have the same issue.
Among the writers there is just one event. -/
theorem Acc.same (a : Acc f G t i w b isO j) (a' : Acc f G u q x b isO j)
    (tw : Touch f G t p i w) (tx : Touch f G u p' q x)
    (hl : G.In w l) (hl' : G.In x l) :
    i = q ∧ (G.Writes w → G.Writes x → w = x) := by
  obtain rfl := a.engine.eq a'.engine
  obtain ⟨n,y,hn,hp,he⟩ := a.point
  have hg := List.getElem?_eq_getElem hn
  have rec₀ := H.multiply (a.engine.mul b isO a.piece) hg hp
  have eq := At.same_event a.point a'.point H.events.upTo hg hp
    (by rw [rec₀.1]; exact rfl : (runs t)[n].own[0]? =
      some [.issue (mmaIssue (product (keys ℓ) (b.mul isO j)))])
  subst q
  refine ⟨rfl,fun hw hx => H.events.unit_write_unique hg he ?_ tw.issued tx.issued
    ⟨hw,tw.not_reads hw⟩ ⟨hx,tx.not_reads hx⟩ hl hl'⟩
  intro _ _ _ _ _ ha hb _ _ hw' hx' _ _
  exact (rec₀.write_index ha hw').trans (rec₀.write_index hb hx').symm

theorem Acc.pipe (a : Acc f G t i w b isO j) (a' : Acc f G u q x b' isO k)
    (tw : Touch f G t p i w) (tx : Touch f G u p' q x)
    (hw : G.Writes w ∨ G.Writes x) (hg : b.g = b'.g)
    (lt : b.mul isO j < b'.mul isO k) : G.BaseCause w x := by
  obtain rfl := a.engine.eq a'.engine
  obtain ⟨_,hi⟩ := a.issue
  obtain ⟨_,hq⟩ := a'.issue
  refine Exec.Pipe.toBase ⟨tw.body,tx.body,i,q,_,_,hi,hq,a.point.po H.events.upTo a'.point lt,?_⟩
  rcases hw with hw | hw
  · rcases a'.operand with ho | ⟨ho,-⟩ <;> simp [Exec.pipes,tw.writes_none hw,ho,hg]
  · rcases a.operand with ho | ⟨ho,-⟩ <;> simp [Exec.pipes,tx.writes_none hw,ho,hg]

theorem Acc.dep (a : Acc f G t i w b isO j) (a' : Acc f G u q x b isO j)
    (tw : Touch f G t p i w) (tx : Touch f G u p' q x)
    (hl : G.In w l) (hl' : G.In x l) (hr : G.Reads w) (hx : G.Writes x) : G.Dep w x := by
  obtain rfl := (a.same H a' tw tx hl hl').1
  obtain ⟨_,hi⟩ := a.issue
  obtain ⟨_,_,he⟩ := tx.write hx
  exact .inr (.inl ⟨hr,i,_,_,_,_,_,_,hi,he⟩)

#print axioms Acc.same
#print axioms Acc.pipe
#print axioms Acc.dep

end Lachesis.FA4.Matrix
