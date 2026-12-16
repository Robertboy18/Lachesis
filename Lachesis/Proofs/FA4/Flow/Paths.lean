import Proofs.FA4.Flow.Book
import Proofs.FA4.Warp.Faults

/-! # Checked paths of runs, including stalled runs -/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
  {inspect : Inspection} {f : Profile ℓ runs} {i : Nat} {r : StepOut Loc} {v v' : State}
  {c : Option Call} {ρ : Valuation}

theorem live_of_exit (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hp : Warp.Inputs ℓ d runs)
    (x : ThreadTape d runs t) (hex : Exited ((ℓ.prog d).env t) (x.st (runs t).length)) :
    x.Live (runs t).length := by
  refine ⟨le_rfl,?_⟩
  cases hi : (runs t).length with
  | zero => rw [x.start]; rfl
  | succ i =>
    rw [hi] at hex
    have hh := List.getElem?_eq_getElem (by omega : i < (runs t).length)
    exact warp_exit hd hc hr hp hh (x.step hh) hex

theorem paths (cert : Checked inspect d) (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hp : Warp.Inputs ℓ d runs) : ∃ f : Profile ℓ runs, Book inspect d f := by
  obtain ⟨wins,hw,he⟩ := warp_elect hd hc hr hp
  apply book cert (wins := wins) ⟨hd,hc,hr,hp,he⟩ hw
  exact fun x hex => (live_of_exit hd hc hr hp x hex).2

theorem Book.nofault (h : Book inspect d f) (hr : (runs t)[i]? = some r)
    (hv : Valid ((ℓ.prog d).env t) v r v')
    (hs : Seen ((ℓ.prog d).env t) v (c.map (Call.eval ρ)))
    (hsh : c.map Call.tag ≠ some .shuffle) (hfree : c.map Call.tag ≠ some .dealloc) :
    v'.fault = false := by
  by_contra! hf
  have hf' : v'.fault = true := by simpa using hf
  cases c with
  | none =>
    have hz := hs.2 _ _ hv
    obtain ⟨_,_,_,_,_,_,⟨k,j,hm⟩,_⟩ := Warp.step_fault hv hf'
    simp [hz] at hm
  | some c =>
    obtain ⟨z,_,⟨g,hcode,-⟩,_,_,hp,_⟩ := hs
    change d.body[v.pc]? = some (g,z) at hcode
    have H := h.input
    rcases warp_fault H.decode H.contract H.run H.read hr hv hf' with
      ⟨_,a,n,he⟩ | ⟨_,_,_,_,_,_,he⟩
    · cases Option.some.inj (hcode.symm.trans he)
      simp only [port,Option.some.injEq,Port.mk.injEq,Call.eval] at hp
      exact hfree (congrArg some hp.1.symm)
    · cases Option.some.inj (hcode.symm.trans he)
      unfold port at hp
      split at hp <;> try contradiction
      split at hp <;> try contradiction
      exact hsh (congrArg some (Port.mk.inj (Option.some.inj hp)).1.symm)

theorem Book.view {test : Check} (h : Book inspect d f) (ht : Checks inspect d test) : View test d f := by
  refine ⟨h.visit ht,?_⟩
  intro t i r hr
  obtain ⟨x,b,hp⟩ := h.pages t
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  obtain ⟨s,l,pc,c,hs,⟨_,_,_,hl⟩,hm,hc,he,hpc,hseen⟩ := hp.casesAt hi
  exact ⟨s,l,pc,c,loadedBase x,_,_,hs,ht hl,hm,hc,he,hpc,x.fault_free hi,hseen,
    x.step hr,h.nofault hr (x.step hr) hseen⟩

end Lachesis.FA4.Cut
