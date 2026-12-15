import Proofs.FA4.Output.History
import Proofs.FA4.Output.Checked
import Proofs.FA4.Statement

/-! # Producing the common history for every execution in the output claim -/

namespace Lachesis.FA4.Out

open Lachesis.Front Cut

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

theorem history (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (complete : (ℓ.prog d).Complete runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) :
    ∃ f : Profile ℓ runs, History d f G := by
  have inputs : Warp.Inputs ℓ d runs := warp_inputs hd hc hr he ha
  obtain ⟨f,h⟩ := Cut.paths (checked_inputs hd) hd hc hr inputs
  obtain ⟨book,coords⟩ := views h
  have mat := Matrix.trace hd hc (book.check Cut.Labels.matrix)
  have P : Protocol.Context d f G := ⟨hc.threads hd,book.protocol,.full he,ha⟩
  obtain ⟨_,correct⟩ := (safe hd hc).2.1
  refine ⟨f,book,coords,⟨hc.threads hd,he,ha,mat,book.protocol,P.flow mat he,
    WarpPoints.publish (S := fun pc => Matrix.marker pc = some .sync)
      hd hc hr inputs he ha book.points.sites (mat.mark (m := .sync)) mat.warp_prior⟩,
    complete.run (complete.not_cancels ?_),(correct runs hr E G he ha).2.1⟩
  have hn : (decodeKernelText text).toOption.map (fun x => x.body.all fun p => match p.2 with
    | .tryCancel .. => false | _ => true) = some true := by native_decide
  rw [hd] at hn
  simp only [Except.toOption, Option.map, Option.some.injEq, List.all_eq_true] at hn
  exact fun _ g a mb cm hm => Bool.false_ne_true (hn (g, .tryCancel a mb cm) hm)

#print axioms history

end Lachesis.FA4.Out
