import Proofs.Kit.Barriers.Access.Isolation
import Proofs.Kit.Copy

/-! # Excluding writes to a shared interval

The address check can ignore shared reads. In particular the descriptors
of a multiply need not be known, since its only output is in Tensor
Memory. An outbound tile transfer writes only to global memory.
-/

namespace Lachesis.Flow.Barriers

/-- Keep only operands needed to exclude writes. Shuffle operands are
already absent from `Watch.shared`. -/
def Writers.inputs : Instr Nat → List (Src Nat)
  | .ld .. => []
  | .mma .. => []
  | .cpBulk (.sp .global) (.sp .shared) _ _ (.tile _) none none false => []
  | i => Watch.shared i

namespace Marked

open Front Exec.Protocol

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {p : Marked ℓ d c t}
  {s s' : State} {r : StepOut Loc} {g : Guard Nat} {i : Instr Nat}
  {inp : Inputs} {place : LocalWord → List Loc}

local notation "e" => ℓ.env d c t

set_option maxHeartbeats 500000 in
theorem no_writes {u} (free : p.band.owner = .unassigned)
    (A : Addressed e inp place) (supports : uses i = some u)
    (h : ∃ args, (Writers.inputs i).mapM (s.val e) = some args ∧ p.band.allow (g,i) args)
    (ht : Took e s i r s') :
    (∀ st ∈ r.own, ∀ b, .acc b ∈ st → b.op.writes → p.loc ∉ b.fp) ∧
      ∀ u ∈ r.unit, ∀ b ∈ u, b.op.writes → p.loc ∉ b.fp := by
  obtain ⟨args,values,test⟩ := h
  unfold Writers.inputs at values
  split at values
  · obtain ⟨_,step⟩ := ht
    simp only [Instr.step,loadStep,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq,Prod.mk.injEq] at step
    obtain ⟨_,_,_,_,_,_,rfl,_⟩ := step
    refine ⟨?_,by simp⟩
    intro st hs b hb wr
    cases List.mem_singleton.mp hs
    obtain ⟨⟨_,_,_⟩,_,eq⟩ := List.mem_map.mp hb
    cases eq
    cases wr
  · obtain ⟨_,step⟩ := ht
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨_,_,_,_,_,_,_,_,_,write,_,_,_,rfl,_⟩ :=
      mmaStep_cases (by simp [KLaunch.env,threadEnv,p.unpaired]) hx step
    refine ⟨by simp,?_⟩
    intro u hu b hb wr mem
    cases List.mem_singleton.mp hu
    rcases List.mem_append.mp hb with rd | out
    · obtain ⟨⟨⟨_,_⟩,_⟩,_,rfl⟩ := List.mem_map.mp rd
      cases wr
    split at out <;> simp at out
    subst b
    unfold Env.mmaCells at write
    obtain ⟨_,_,hit⟩ := mapM_mem write _ mem
    obtain ⟨_,loc,eq⟩ := Option.bind_eq_some_iff.mp hit
    cases eq
    exact nonshared (by decide) loc
  · obtain ⟨_,step⟩ := ht
    obtain ⟨_,_,_,_,_,_,_,_,dest,rfl,_⟩ := step_cpTileStore step
    refine ⟨by simp [storeRec],?_⟩
    intro u hu b hb wr mem
    cases List.mem_singleton.mp hu
    rcases List.mem_cons.mp hb with rfl | last
    · cases wr
    cases List.mem_singleton.mp last
    obtain ⟨_,_,loc⟩ := mapM_mem dest _ mem
    exact nonshared (by decide) loc
  have fit : p.Fits (g,i) r := by
    by_cases eq : (Band.audit [p.band]).inputs i = Watch.shared i
    · exact inspected A supports (fun _ => ⟨args,by rwa [eq],test⟩) ht
    unfold Watch.inputs Watch.request at eq
    split at eq
    · exact unchanged (fun _ => rfl) ht
    apply False.elim
    apply eq
    simp only [Band.audit]
    cases Watch.shared i <;> rfl
  constructor
  · intro st hs b hb _ mem
    simpa [free] using fit.1 st hs b hb mem
  intro u hu b hb _ mem
  simpa [free] using fit.2 u hu b hb mem

#print axioms no_writes

end Marked
end Lachesis.Flow.Barriers
