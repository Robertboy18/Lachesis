import Proofs.FA4.Invariance.Result
import Proofs.FA4.Invariance.Realize

/-!
# Bitwise determinism and batch invariance of FA4 forward

`determinism` gives identical final bits at every covered O and LSE element of two executions of one launch. `batch_invariance` needs agreement only at the selected batch index. Both results apply to the edited `kernels/fa4-1cta.ptx` on the same rows as `attention` in `Theorem.lean`.

## What can vary

`SameBatch` fixes, at one batch index of the two launches, the sequence lengths, head count, scale bits and logical Q, K and V half words, and with them each row's budget `κ`. The launch addresses, valid strides, padding, other batches, batch count and number of persistent CTAs can all differ. Each launch meets `Contract`, `Shape` and `Values f16`, and the covered rows are those of `attention`: budget `κ` over all `seqK` keys at most 2¹⁰.

## The hardware premise

Both complete admitted executions have exiting register histories in which every active approximate instruction (`ex2`, `rcp`, `lg2`) returns the same function `φ` of its decoded program counter and source words. In `hardware/index/numerics.md`, T908 found each of these instructions to be one run-time function inside PTX's bounds, the same under ptxas 12.9 to 13.3 and bit-identical on sm_80, sm_90a and sm_103a. T909 found run-time copies on different lanes, warps and CTAs always agreeing, while ptxas folds a constant input to a different value; `φ` takes the site, so a folded site may differ. The premise covers one compiled binary on one arithmetic implementation.

`common_choices` proves that every `Legal` function, one returning an allowed result wherever PTX allows one (as T908 found the hardware's own to do), works simultaneously for some complete admitted execution of every contract launch. The equality theorems quantify over every pair using a common function. They impose no coupling of schedules, elections, memory events or MMA choices.

## What is trusted

* Lean's kernel and, for the finite checks by `native_decide`, Lean's compiler.
* The model and front end in `Lachesis/trusted.txt`, including the departures marked in `Lachesis/SURFACE.md`. D15 uses MMA-Sim for tensor-core arithmetic on the B300. D37 leaves results on nonfinite MMA operands open. The model's progress guarantees use D-FAIR.
* The launch and input specification in `Contract.lean`, `Shape.lean` and `Output/Statement.lean` (`text`, `Contract`, `Shape`, `Values`, `seqQ`, `seqK`, `heads`, `batches`, `arg`, `word16`, `input`, `scale`, `size`, `charge` and `κ`).
* The comparison and its premise in `Invariance/Compare.lean` and `Invariance/Execution.lean` (`SameBatch`, `RunsWith`, `FixedApprox`, `ApproxStep`, `Legal`). `ThreadTape` in `Flow/Reply.lean` uses `Tape` in `Kit/Flow/Tape.lean` to retain the states generating each thread's records.
* The final bytes in `SameResult` below and `FinalWords` in `Invariance/Result.lean`, using `oBytes`, `lseAt`, `bytesAt` and `Ends` (the coherence-last writes, `Kit/Value/Final.lean`).
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (f16)

variable {ℓ ℓ' : KLaunch} {d : KDecoded} {E E' : Type}
  {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {φ : Nat → List Nat → Nat}

/-- Each element has a unique final word in each execution, with common
bits across the two executions. The addresses need not agree. -/
def SameResult (d : KDecoded) {ℓ ℓ' : KLaunch} {E E' : Type}
    (X : Exec (ids (Thread ℓ) Nat Nat Loc) E) (Y : Exec (ids (Thread ℓ') Nat Nat Loc) E')
    (i e h b : Nat) : Prop :=
  ∃ o < 2^16, ∃ l < 2^32, FinalWords d X i e h b o l ∧ FinalWords d Y i e h b o l

/-- At each qualifying row of batch `b`, both launches store the same
O and LSE words at their own logical output addresses. -/
theorem batch_invariance {Y : Exec (ids (Thread ℓ') Nat Nat Loc) E'} {b : Nat}
    (hd : decodeKernelText text = .ok d)
    (hc : Contract ℓ d) (hs : Shape ℓ d) (hv : Values f16 ℓ d) (hx : RunsWith φ ℓ d X) (ha : X.Admitted)
    (hc' : Contract ℓ' d) (hs' : Shape ℓ' d) (hv' : Values f16 ℓ' d) (hy : RunsWith φ ℓ' d Y) (ha' : Y.Admitted)
    (q : SameBatch d ℓ ℓ' b) (hb : b < batches ℓ) (hb' : b < batches ℓ') :
    ∀ i < seqQ ℓ, ∀ e < 128, ∀ h < heads ℓ, κ f16 0 ℓ d (seqK ℓ) i h b ≤ 2^10 → SameResult d X Y i e h b := by
  intro i hi e he h hh hk
  have budget (j) (hj : j < seqK ℓ) : scale ℓ * size f16 0 ℓ d i j h b ≤ 2^10 :=
    (le_maxOver (f:=fun j => scale ℓ * size f16 0 ℓ d i j h b) hj).trans hk
  obtain ⟨a,hz,o,ho,l,hl,hfinal,hfin,⟨y,hf,hm⟩,norm⟩ :=
    Exact.output hd hc hs hv hx ha hi he hh hb budget
  obtain ⟨a',hz',o',-,l',-,hfinal',-,⟨y',hf',hm'⟩,norm'⟩ :=
    Exact.output hd hc' hs' hv' hy ha' (hi.trans_eq q.queries) he (hh.trans_eq q.headCount)
      hb' (q.bound hi hh hk)
  have hz₀ : a.B.z = a'.B.z := by rw [q.keys] at hz; omega
  obtain ⟨hmax,hsum,w,hw,hw',hwf,hwb⟩ := a.agree a' q hi hh hz₀ he
  have hg := a.group.trans a'.group.symm
  rw [← q.scale,← hmax,← hg,← hsum] at hf'
  have hy := Exact.decoded hf hf' rfl
  have hL := Exact.finite hm hm' (by simp only [List.map_cons,List.map_nil,hy]) hfin
  obtain ⟨z,hi,lo,hc,heq,hp,hpfin⟩ := norm w hw hwf hwb
  obtain ⟨z',hi',lo',hc',heq',hp',-⟩ := norm' w hw' hwf hwb
  rw [← hg,← hsum] at hp'
  have hO : o = o' := heq.trans ((Exact.half hc hc' (by omega : e%2 < 2)
    (Exact.decoded hp hp' rfl) hpfin).trans heq'.symm)
  exact ⟨o,ho,l,hl,hfinal,by rwa [hO,hL]⟩

/-- Two executions of a single launch agree on all covered O and LSE bytes. -/
theorem determinism {Y : Exec (ids (Thread ℓ) Nat Nat Loc) E'}
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hs : Shape ℓ d) (hv : Values f16 ℓ d)
    (hx : RunsWith φ ℓ d X) (ha : X.Admitted) (hy : RunsWith φ ℓ d Y) (ha' : Y.Admitted) :
    ∀ b < batches ℓ, ∀ i < seqQ ℓ, ∀ e < 128, ∀ h < heads ℓ,
      κ f16 0 ℓ d (seqK ℓ) i h b ≤ 2^10 → SameResult d X Y i e h b := by
  intro b hb
  exact batch_invariance hd hc hs hv hx ha hc hs hv hy ha'
    ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩ hb hb

#print axioms determinism
#print axioms batch_invariance

end Lachesis.FA4.Out
