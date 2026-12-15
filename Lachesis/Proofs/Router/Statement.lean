import Proofs.Router.Thread
import Proofs.Router.Explore
import Proofs.Router.Stall
import Proofs.Router.Safety
import Proofs.Router.Sample
import Proofs.Kit.Realizable

/-!
# From the lane proofs to every launch

A completed path supplies a trace of all the thread's effects. The
safety judgment also concerns unfinished executions. The same path
proof rules out a first bad prefix and a permanently missing supplier.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded}

/-- The pinned router has no undefined, racy, faulty or hanging execution
under the launch contract, for any logit and any approximation result.
The 800-step bound holds even for unfinished admitted executions. -/
theorem safe (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) :
    (ℓ.prog d).Safe := by
  have path (y : Challenge ℓ d) := (thread hc y).1
  refine ⟨?_,⟨800,?_⟩,no_hang hd hc.toLaunch path⟩
  · rintro ⟨runs,hr,⟨t,s,hs,hx,hv⟩,E,G,he,ha⟩
    rcases (explored hd hc.toLaunch path hr he ha t s hs).1 with ⟨r,z,h⟩ | ⟨h,_⟩
    · exact hv _ _ h
    · exact hx h
  · intro runs hr E G he ha
    have cert (t) := (explored hd hc.toLaunch path hr he ha t _ (hr.1 t).choose_spec).2
    exact ⟨fun t => (cert t).1,trace_safe hd hc.toLaunch hr he ha (fun t => (cert t).2)⟩

/-- In every admitted execution of the runs, complete or not, each grid-wide
byte a thread writes is a byte of an output array the launch provides.
`Safe` checks accesses only against allocations and variables. This is
the stronger fact the lane proofs give. -/
theorem confined (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (hr : (ℓ.prog d).Runs runs)
    {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
    (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted) {e : E} {l : Loc}
    (hw : G.Writes e) (hi : ¬G.IsInit e) (hl : G.In e l) (hb : l.ByteAt none) :
    ∃ x, x.input = false ∧ ptr ℓ x ≠ 0 ∧ ∃ j < bytes ℓ x, ℓ.allocLoc 1 (ptr ℓ x + j) = some l := by
  have path (y : Challenge ℓ d) := (thread hc y).1
  exact written_output hd hr he
    (fun t => (explored hd hc.toLaunch path hr he ha t _ (hr.1 t).choose_spec).2.2) hw hi hl hb

/-- Safety alone suffices for existence, even before imposing the count bound. -/
theorem realizable_of_safe (hd : decodeKernelText text = .ok d) (hc : Launch ℓ d)
    (hs : (ℓ.prog d).Safe) :
    ∃ runs, (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Runs runs ∧
      ∃ (E : Type) (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E),
        (ℓ.prog d).Executes runs G ∧ G.Admitted := by
  obtain ⟨h1,hp,_,_,_,_,_,_,_,hbar,_⟩ := Decoded.of hd
  obtain ⟨hu,⟨n,hn⟩,hh⟩ := hs
  exact Realizable.realizable hd h1 hp (Realizable.counts_of_immediate hbar)
    (by simp [Realizable.Elements,hc.maps]) hu
    ⟨n,fun rs hr E G he ha => (hn rs hr E G he ha).1⟩ hh

/-- Each admitted launch has at least one complete execution. -/
theorem realizable (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) :
    ∃ runs, (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Runs runs ∧
      ∃ (E : Type) (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E),
        (ℓ.prog d).Executes runs G ∧ G.Admitted :=
  realizable_of_safe hd hc.toLaunch (safe hd hc)

#print axioms safe
#print axioms realizable
#print axioms confined

end Lachesis.Router
