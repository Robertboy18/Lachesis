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

variable (H : Execution d f G)
include H

theorem Execution.multiply {n : Nat} {r : StepOut Loc} (ht : multiplyAt ℓ t (f.wins t) p)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = p) :
    (product (keys ℓ) p).Record (reads t.1 (product (keys ℓ) p)) (dest t.1 (product (keys ℓ) p)) r := by
  subst p
  rcases H.matrix.record hr (.inl ht) with ⟨-,h⟩ | ⟨h,-⟩
  · exact h
  · exact (h.not_multiply ht).elim

end Lachesis.FA4.Matrix
