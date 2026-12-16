import Proofs.FA4.Flow.Inspect
import Proofs.FA4.Output.InputCheck

/-! # One profile for safety and values

An inspection sees the same log as the path checker. Retaining the
coordinates of a tensor load therefore only requires strengthening that
inspection. Project the original book without choosing a second tape.
-/

namespace Lachesis.FA4

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs}

theorem Cut.Page.weaken {a b : Cut.Inspection} {t : Thread ℓ} {x : ThreadTape d runs t}
    {rs : List Cut.Row} (p : Cut.Page a f x rs)
    (le : ∀ ⦃frame go x y l⦄, a d.body.toArray frame go x y l → b d.body.toArray frame go x y l) :
    Cut.Page b f x rs := by
  have r := p.route
  refine ⟨⟨r.bounds,r.ordered,?_,r.follows,r.finish⟩,p.position,p.exit⟩
  intro s hs ht
  obtain ⟨l,⟨u,v,hl,hx⟩,hm⟩ := r.complete s hs ht
  exact ⟨l,⟨u,v,hl,le hx⟩,hm⟩

theorem Cut.Book.weaken {a b : Cut.Inspection} (h : Cut.Book a d f)
    (le : ∀ ⦃frame go x y l⦄, a d.body.toArray frame go x y l → b d.body.toArray frame go x y l) :
    Cut.Book b d f := by
  refine ⟨h.input,fun t => ?_⟩
  obtain ⟨x,rs,p⟩ := h.pages t
  exact ⟨x,rs,p.weaken le⟩

namespace Out

open Cut

def inspectInputs (table : Census) : Inspection := fun code a go x y l =>
  inspectAll table code a go x y l && loadCheck a l

theorem views {table : Census} (h : Book (inspectInputs table) d f) :
    Book (inspectAll table) d f ∧ View loadCheck d f :=
  ⟨h.weaken fun {_ _ _ _ _} hi => (Bool.and_eq_true_iff.mp hi).1,
   h.view fun {_ _ _ _ _} hi => (Bool.and_eq_true_iff.mp hi).2⟩

#print axioms views

end Out
end Lachesis.FA4
