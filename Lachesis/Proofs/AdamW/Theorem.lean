import Proofs.AdamW.Thread
import Proofs.Kit.Realizable

/-!
# Transformer Engine's FusedAdam (four FP32 lists, 32-bit indices): safe in AdamW and L2 modes

**What is proved.** For the edited fast-math PTX of Transformer Engine's FusedAdam kernel, every launch the contract
admits is safe in both AdamW and L2 modes (`safe`: no admitted execution races, faults or hangs) and has a complete
admitted execution (`realizable`). `output` in `Proofs/AdamW/Output.lean` adds the values: each element's final
parameter and moments are finite and within an explicit absolute error of the exact update, for every element whose
own inputs meet its numeric premises.

**The kernel.** `kernels/te-fused-adam.ptx` is FusedAdam's instantiation for four FP32 lists (gradients,
parameters, first and second moments, the last three updated in place) with `int32_t` indices, 512 threads and ILP 4,
from Transformer Engine (NVIDIA/TransformerEngine commit 0e5243c5), compiled by NVCC 13.3.73 with Transformer Engine's
flags (`-O3`, `--use_fast_math`), for `sm_100a` where its build uses the generic `sm_100`. The `te-fused-adam` entry
of `kernels/index.json` records the edits: `.rn` written on 52 unmarked float adds, subtracts and multiplies,
which PTX lets the compiler contract into fused multiply-adds (S:11663–11667, S:11777–11781, S:11893–11897), and
`.uni` dropped from 2 branches. With ptxas 13.3 for `sm_100a`, the `.rn` edit takes the compiled code from 32 FFMA
instructions to 24.
-/

namespace Lachesis.Adam

open Front

/-- **FusedAdam is safe in AdamW and L2 modes, for every launch the contract admits.** The program decoded from the
edited fast-math PTX is safe (`Prog.Safe`): nothing undefined, no race or other wrong step in any admitted execution,
every thread's run bounded, nothing faulty at the end, and no hang (under D-FAIR).

The contract (`Contract`) is the host's launch: a one-dimensional grid of at most 320 CTAs of 512 threads, one per
block-table entry, each naming one of the 36 tensor slots and a chunk that starts inside its tensor, no (tensor,
chunk) pair assigned twice; mode 0 (L2) or 1 (AdamW); tensors of fewer than 2³¹ − 1 elements (larger ones dispatch to
the 64-bit-index instantiation); and naturally aligned, initialized, pairwise disjoint FP32 views for the gradients,
parameters and both moments of every tensor the launch uses (`Contract.tensors`, `Contract.disjoint`). The chunk size
must be positive and at most 2³¹ − 2048, which keeps the loop's signed increment `i_start += 2048` from wrapping.
Transformer Engine's Python optimizer passes 65,536; its C API can pass up to `INT_MAX`
(`transformer_engine/common/multi_tensor/adam.cu:1043, 724–728` and `multi_tensor_apply.cuh:77–93` at that commit),
and chunks above the cap are not covered. -/
theorem safe {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Contract ℓ d) :
    (ℓ.prog d).Safe := by
  have h := Decoded.of hd
  have ⟨hp,calm,hw,_⟩ := h.2.2.2
  exact Flow.private_safe (Own ℓ) (bound ℓ) hc.admits hp.2.2.2 hp.2.1 calm hw
    (fun _ _ => Own.init hc) (fun _ _ _ => Own.unique hc) (fun _ _ => Own.not_param)
    (fun _ => thread hc h)

#print axioms safe

/-- Complete thread runs with an admitted execution of the launch. -/
def HasCompleteExecution (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ runs, (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Runs runs ∧
    ∃ (E : Type) (X : Exec (ids (Finish.Th ℓ) Nat Nat Loc) E), (ℓ.prog d).Executes runs X ∧ X.Admitted

/-- Every launch the contract admits has a complete execution. -/
theorem realizable {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} (hc : Contract ℓ d) :
    HasCompleteExecution ℓ d := by
  obtain ⟨h1,hp,_,_,calm,_⟩ := Decoded.of hd
  have counts : Realizable.Counts ℓ d := by
    intro j g b x w h
    exact (Bool.false_ne_true (calm _ (List.mem_of_getElem? h))).elim
  obtain ⟨hu,⟨n,hn⟩,hh⟩ := safe hd hc
  exact Realizable.realizable hd h1 hp counts (by simp [Realizable.Elements,hc.maps]) hu
    ⟨n,fun rs hr E X hx ha => (hn rs hr E X hx ha).1⟩ hh

private theorem sample_sat (adamw : Bool) :
    ∃ d, decodeKernelText text = .ok d ∧ Contract (sample adamw) d := by
  have h := decoded
  cases hd : decodeKernelText text with
  | error e => rw [hd] at h; contradiction
  | ok d =>
    rw [hd] at h
    obtain ⟨hw,hl⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    exact ⟨d,rfl,sample_contract (by cases adamw <;> assumption)⟩

/-- The AdamW sample uses a full chunk and two tails, including a
single-element tail in the second CTA. -/
theorem contract_sat : ∃ d, decodeKernelText text = .ok d ∧ Contract sample d :=
  sample_sat true

/-- The same three-CTA launch in L2 mode satisfies the contract. -/
theorem l2_contract_sat : ∃ d, decodeKernelText text = .ok d ∧ Contract (sample false) d :=
  sample_sat false

/-- The L2 sample has complete runs with an admitted execution. -/
theorem l2_realizable :
    ∃ d, decodeKernelText text = .ok d ∧ (sample false).arg 10 = 0 ∧ HasCompleteExecution (sample false) d := by
  obtain ⟨d,hd,hc⟩ := l2_contract_sat
  exact ⟨d,hd,rfl,realizable hd hc⟩

/-- The AdamW sample has complete runs with an admitted execution. -/
theorem adamw_realizable :
    ∃ d, decodeKernelText text = .ok d ∧ sample.arg 10 = 1 ∧ HasCompleteExecution sample d := by
  obtain ⟨d,hd,hc⟩ := contract_sat
  exact ⟨d,hd,rfl,realizable hd hc⟩

#print axioms realizable
#print axioms contract_sat
#print axioms l2_contract_sat
#print axioms l2_realizable
#print axioms adamw_realizable

end Lachesis.Adam
