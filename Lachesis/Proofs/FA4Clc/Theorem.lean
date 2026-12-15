import Proofs.FA4Clc.Statement
import Proofs.FA4Clc.Sample

/-!
# FlashAttention-4's causal forward kernel with cluster launch control

**The kernel.** `kernels/fa4-clc-causal.ptx` is the Blackwell forward kernel for bf16 inputs and head
dimension 128, with the edits recorded in `kernels/index.json`. Each running CTA starts with its own
tile and asks to cancel another cluster. On success it takes over that cluster's tile and can ask again.
On failure it finishes its current work and exits. Each cluster has one CTA of 512 threads.

**The launch.** `Contract` takes the B300, the shared memory, tensor maps and buffers of the forward kernels
(`FA4.Forward`) and the grid, sections, dividers and index bound for this scheduler. It allows arbitrary
input values and scale. The causal mask changes the number of key blocks from tile to tile. Even when the
signed count is zero or negative, the kernel executes its first iteration. The three launches in `Sample`
include a short final section and a query sequence longer than the key sequence.

**What is proved.** `causal` covers every launch in the contract and every cancellation schedule the model
admits. Safety includes prefixes stopped anywhere. The proof follows each tile from the cancellation response
through the barrier phases that order its transfers, and uses the scheduler's ownership of the tile to separate
the output stores. Existence of a complete execution is a separate conclusion. The values of O and LSE and
their numerical error are outside this claim.

**What is trusted.** Lean's kernel, the model and front end (`Lachesis/trusted.txt`), the definitions of
`text`, `Contract` and `realizable`, and Lean's compiler for the finite checks by `native_decide`.
The result uses the model's departures from PTX (`Lachesis/SURFACE.md`), including D-FAIR for progress.
-/

namespace Lachesis.FA4Clc

open Front

/-- The PTX decodes. For every launch its contract admits, no execution races, reads uninitialized
memory, takes an undefined step, faults or hangs, and some complete run has an admitted execution. -/
theorem causal :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ ℓ, Contract ℓ d →
      (ℓ.prog d).Safe ∧ realizable ℓ d := by
  cases hd : decodeKernelText text with
  | error => have h := decodes; rw [hd] at h; cases h
  | ok d => exact ⟨d,rfl,fun _ hc => ⟨safe hd hc,complete hd hc⟩⟩

/-- All three grids admit a complete execution and satisfy the same safety guarantee. -/
theorem examples :
    ∃ d, decodeKernelText text = .ok d ∧ ∀ ℓ ∈ [one, two, three], (ℓ.prog d).Safe ∧ realizable ℓ d := by
  obtain ⟨d,hd,all⟩ := causal
  obtain ⟨a,b,c⟩ := contract_sat hd
  refine ⟨d,hd,fun ℓ mem => all ℓ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> assumption

#print axioms causal
#print axioms examples

end Lachesis.FA4Clc
