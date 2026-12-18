import Proofs.FA4.Warp.Alignment
import Proofs.Kit.Warp.Faults

/-! # Faults before admission

A speculative record can fault at an indexed shuffle with a missing
sender, or at a deallocation whose lanes offer different bases.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Warp

variable {d : KDecoded} {ℓ : KLaunch} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i : Nat} {s s' : TState Reg} {r : StepOut Loc}

private def broadcast : Instr Reg → Bool
  | .shfl .idx _ _ _ _ (.imm 31) _ => true
  | _ => false

private theorem broadcast_site (hd : decodeKernelText text = .ok d)
    {pc : Nat} {g : Guard Reg} {z : Instr Reg}
    (h : d.body[pc]? = some (g,z)) (hz : needsLane z) :
    ∃ dst pred a b mask, z = .shfl .idx dst pred a b (.imm 31) mask := by
  have hb : (decodeKernelText text).toOption.map (fun d => d.body.all fun x =>
      !needsLane x.2 || broadcast x.2) = some true := by native_decide
  rw [hd] at hb
  have hx := List.all_eq_true.mp (Option.some.inj hb) _ (List.mem_of_getElem? h)
  have : broadcast z := by simpa [hz] using hx
  unfold broadcast at this
  split at this
  · exact ⟨_,_,_,_,_,rfl⟩
  · cases this

theorem warp_fault (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hri : (runs t)[i]? = some r) (hv : Valid ((ℓ.prog d).env t) s r s') (hf : s'.fault = true) :
    (∃ g a n, d.body[s.pc]? = some (g,.dealloc a n)) ∨
    (∃ g dst pred a b mask, d.body[s.pc]? = some (g,.shfl .idx dst pred a b (.imm 31) mask)) := by
  obtain ⟨_,_,_,_,C,hok⟩ := warp_facts hd
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_,_,_,_,hcode,_⟩ | ⟨_,_,_,_,_,_,_,g,z,hcode,hz⟩⟩ :=
    fault_cases (C := C) (full_warps hd hc) hr (fun line _ => line_of_ok hok line)
      (fun h h' => meet_sites hok (warp_block hd hc) hr hP h h') hri hv hf
  · exact .inl ⟨_,_,_,hcode⟩
  · obtain ⟨_,_,_,_,_,rfl⟩ := broadcast_site hd hcode hz
    exact .inr ⟨_,_,_,_,_,_,hcode⟩

theorem warp_exit (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hr : (ℓ.prog d).Runs runs) (hP : Inputs ℓ d runs)
    (hri : (runs t)[i]? = some r) (hv : Valid ((ℓ.prog d).env t) s r s')
    (he : Exited ((ℓ.prog d).env t) s') : s'.fault = false := by
  by_contra hf
  have hf : s'.fault = true := by simpa using hf
  have h0 := (stepFacts hv).1
  rcases warp_fault hd hc hr hP hri hv hf with ⟨g,a,n,hcode⟩ | ⟨g,dst,pred,a,b,mask,hcode⟩
  all_goals
    unfold Valid at hv
    rw [env_code,hcode] at hv
    unfold Exited at he
    rw [env_code] at he
    rcases post_of_step hv with ⟨_,c,h⟩ | ⟨_,_,rfl⟩
    case inr => simp [TState.adv,h0] at hf
  · obtain ⟨mt,v,u,_,_⟩ := c
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,_,_,ht⟩ := h
    obtain ⟨_,_,⟨_,_,rfl⟩ | ⟨_,_,rfl⟩⟩ := tcStep_cases ht
    · simp [TState.adv,h0] at hf
    · cases he.symm.trans hcode
  · simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,ht⟩ := h
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ht
    obtain ⟨_,_,_,_,_,_,ht⟩ := ht
    split at ht <;> cases ht
    · generalize c.1 _ = ox at hf he
      cases ox with
      | none => cases he.symm.trans hcode
      | some _ => simp [TState.adv,h0] at hf
    · cases he.symm.trans hcode

end Lachesis.FA4
