import Proofs.FA4.Output.Result

/-! # The incoming O row of a key block

Observe O where it is consumed, as C of the first PV product. On the
first block there is no such read. Its accumulator is +0 by `Mma.outs`,
irrespective of what previously occupied the cells. On a later block keep
the operand and its reads-from witnesses for the rescale proof.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c row : Nat} {b : Block ℓ c} {t : Thread ℓ}

abbrev AccInput (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (b : Block ℓ c) := (Matrix.timeline f G c).Incoming c f G b b.z

theorem History.acc_input (H : History d f G) (b : Block ℓ c) (ht : Engine f c t) (hr : row < 128) :
    ∃ O, AccInput f G b row O := by
  have hm := ht.product b true
  obtain ⟨n,hn,hp⟩ := H.reached (H.matrix.matrix.required (.inl hm))
  have hg := List.getElem?_eq_getElem hn
  have U := H.recorded ht (by decide : 0 < 8) hg hp
  exact U.incoming (H.facts c) H.sound (by
    rw [b.at_mul true (by decide : 0 < 8)]
    simp [Part.op,pv]) hr

#print axioms History.acc_input

end Lachesis.FA4.Out
