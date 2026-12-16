import Proofs.FA4.Output.History
import Proofs.FA4.Output.Checked
import Proofs.FA4.Statement

/-! # Producing the common history for every execution in the output claim -/

namespace Lachesis.FA4.Out

open Lachesis.Front Cut

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- Recover the checked profile and the history on the given exiting tapes.
The caller can keep its register tapes for reasoning about silent steps. -/
theorem history_on (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (ha : G.Admitted)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (x : ∀ t, ThreadTape d runs t)
    (hex : ∀ t, Exited ((ℓ.prog d).env t) ((x t).st (runs t).length)) :
    ∃ f : Profile ℓ runs, History d f G ∧
      ∀ t, ∃ rs, Page (inspectAll (census d.body.toArray)) f (x t) rs := by
  have inputs : Warp.Inputs ℓ d runs := warp_inputs hd hc hr he ha
  obtain ⟨wins,hw,hel⟩ := warp_elect hd hc hr inputs
  obtain ⟨f,h,pages⟩ := book_on (checked_inputs hd) ⟨hd,hc,hr,inputs,hel⟩ hw
    (fun y e => (live_of_exit hd hc hr inputs y e).2) x (fun t _ => hex t)
  obtain ⟨book,coords⟩ := views h
  have mat := Matrix.trace hd hc (book.check Cut.Labels.matrix)
  have P : Protocol.Context d f G := ⟨hc.threads hd,book.protocol,.full he,ha⟩
  obtain ⟨_,correct⟩ := (safe hd hc).2.1
  refine ⟨f,⟨book,coords,⟨hc.threads hd,he,ha,mat,book.protocol,P.flow mat he,
    WarpPoints.publish (S := fun pc => Matrix.marker pc = some .sync)
      hd hc hr inputs he ha book.points.sites (mat.mark (m := .sync)) mat.warp_prior⟩,
    fun t => ⟨_,(x t).last_run,hex t⟩,(correct runs hr E G he ha).2.1⟩,fun t => ?_⟩
  obtain ⟨rs,p⟩ := pages t
  exact ⟨rs,p.weaken (fun {_ _ _ _ _} h => (Bool.and_eq_true_iff.mp h).1)⟩

theorem history (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (complete : (ℓ.prog d).Complete runs)
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) :
    ∃ f : Profile ℓ runs, History d f G := by
  suffices exits : ∀ t, Cut.Exits d runs t by
    choose v hv hex using exits
    choose x hx using fun t => Flow.of_run (hv t)
    obtain ⟨f,H,-⟩ := history_on hd hc ha hr he x fun t => by rw [hx t]; exact hex t
    exact ⟨f,H⟩
  refine complete.run (complete.not_cancels ?_)
  have hn : (decodeKernelText text).toOption.map (fun x => x.body.all fun p => match p.2 with
    | .tryCancel .. => false | _ => true) = some true := by native_decide
  rw [hd] at hn
  simp only [Except.toOption, Option.map, Option.some.injEq, List.all_eq_true] at hn
  exact fun _ g a mb cm hm => Bool.false_ne_true (hn (g, .tryCancel a mb cm) hm)

#print axioms history

end Lachesis.FA4.Out
