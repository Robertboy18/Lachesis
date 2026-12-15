import Proofs.FA4.Flow.Inspect

/-! # The finite certificate for the decoded kernel -/

namespace Lachesis.FA4.Cut

open Lachesis.Front (KDecoded decodeKernelText)

theorem accepted : (decodeKernelText text).toOption.map accepts = some true := by native_decide

theorem checked {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    Checked (inspectAll (census d.body.toArray)) d := by
  have h := accepted
  rw [hd] at h
  exact Option.some.inj h

end Lachesis.FA4.Cut
