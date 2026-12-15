import Proofs.FA4.Warp.Records
import Proofs.Kit.Warp.Elected

/-! # Each enabled warp port has a step

There is always a legal register-round word. For another election a
lane may repeat its saved choice. Its range comes from the supplier's
successful election. No choice at the next step must already be a
meeting of a new execution.
-/

namespace Lachesis.FA4.Meetings

open Lachesis.Front Lachesis.Flow Lachesis.Warp

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {wins : Thread ℓ → Bool} {t : Thread ℓ} {v : State} {c : Effect}

private theorem present (hw : ℓ.nthreads % 32 = 0) {n : Nat} (hn : n < 32) :
    ((ℓ.prog d).env t).lanes.testBit n := by
  change (ℓ.env d t.1 t.2).lanes.testBit n
  rw [KLaunch.env_lanes,List.filter_eq_self.2 (by
    intro k hk
    apply decide_eq_true
    have := List.mem_range.mp hk
    have := t.2.isLt
    omega),sum_two_pow,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hn

theorem can (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : Seen ((ℓ.prog d).env t) v (some c)) (ht : handles c.tag)
    (hf : v.fault = false) (hr : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) v)
    (hE : Elections ℓ d runs wins) :
    ∃ r v', Valid ((ℓ.prog d).env t) v r v' := by
  let mt : Meet := (fun _ => none, .arrived 0, .arrived 32)
  obtain ⟨z,ds,⟨g,hg,hon⟩,hm⟩ := hs
  apply Can.valid hg hon hf
  have hp := at_port hm ht
  generalize c.tag = tag at hp
  cases hp with
  | shuffle h =>
    refine ⟨mt,?_⟩
    simp only [Instr.step,h,Option.bind_eq_bind,Option.bind_some]
    simp [meetStep,Instr.mask,TState.val,guard,full]
    split <;> exact ⟨_,_,rfl⟩
  | elect =>
    obtain ⟨n,hn,hv⟩ := hE.eligible hr hf
    have hl := present (d := d) (t := t) (full_warps hd hc) hn
    refine ⟨(mt,n),?_⟩
    simp [Instr.step,hv,hl,hn,meetStep,Instr.mask,TState.val,guard,full]
    split <;> exact ⟨_,_,rfl⟩
  | ballot h =>
    refine ⟨mt,?_⟩
    simp only [Instr.step,h,Option.bind_eq_bind,Option.bind_some]
    simp [meetStep,Instr.mask,TState.val,guard,full]
    split <;> exact ⟨_,_,rfl⟩
  | barrier =>
    refine ⟨mt,?_⟩
    simp [Instr.step,meetStep,Instr.mask,TState.val,guard,full]
    split <;> exact ⟨_,_,rfl⟩
  | register =>
    have hw : ((ℓ.prog d).env t).wg = some (.wg t.1 (t.2.val/128)) := rfl
    refine ⟨(mt,.wg 0 0),?_⟩
    simp [Instr.step,hw,meetStep,Instr.mask,TState.val,guard,full]
    split <;> exact ⟨_,_,rfl⟩

end Lachesis.FA4.Meetings
