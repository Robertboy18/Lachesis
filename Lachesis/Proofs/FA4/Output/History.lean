import Proofs.FA4.Memory
import Proofs.FA4.Output.Paths
import Proofs.Kit.Value.Transfer

/-! # An admitted execution of complete runs, indexed by the safety proof's profile -/

namespace Lachesis.FA4.Out

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- All projections refer to one path for each thread. The matrix hand-offs
are the ones used in the proof of safety. -/
structure History (d : KDecoded) (f : Profile ℓ runs)
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  book : Cut.Book (Cut.inspectAll (Cut.census d.body.toArray)) d f
  coordinates : Cut.View loadCheck d f
  matrix : Matrix.Execution d f G
  exits : ∀ t, Cut.Exits d runs t
  sound : ¬G.Wrong

namespace History

variable (H : History d f G)
include H

theorem valid : ¬G.Invalid := fun h => H.sound (.inr (.inr (.inr (.inl h))))

theorem allocator : Allocator.Context d f G :=
  ⟨H.book.allocator Cut.allocation,H.book.scope H.matrix.events,H.matrix.threads,H.matrix.events,
    H.matrix.admitted,H.matrix.labels,H.matrix.flow⟩

theorem staging : Staging.Trace d f :=
  Staging.trace H.book.input.decode H.book.input.contract (H.book.check Cut.Labels.matrix)

theorem reached {t : Thread ℓ} {p : Point} (hp : f.Prior d t p) : f.reached t p := by
  obtain ⟨_,hr,he⟩ := H.exits t
  exact hp.exit hr he

end History

end Lachesis.FA4.Out
