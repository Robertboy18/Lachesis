import Proofs.Small.LastArriver.Exec
import Proofs.Kit.Realizable

/-!
# Many CTAs add to one counter, and the last to arrive sums what all wrote: safe, with its output

**What is proved** (`claim`). Take any one-dimensional launch of `G` CTAs that the contract admits whose four pointers
name their words in allocations (`Words`: `G` input words, `G` partial words, one counter word and one output word,
each 4-byte aligned), apart from each other (`Apart`), with the counter starting at zero (`Zero`) and the input written
by the host (`Filled`). The kernel is safe (`Prog.Safe`: no admitted execution races, faults or hangs, under fair
scheduling, D-FAIR). In every
admitted execution of complete runs, the last arriver's store to the output word is that word's only write besides the
initial value and its last, and it stores a left fold of `add.rn.f32` from `+0` over the `G` partials in index order
(the rounded sum at each step, or any NaN where a step gives a NaN), partial `j` being the number CTA `j` loaded from
input word `j` (`Output`). A complete run with an admitted execution
exists, so this is not vacuous. `input_read` shows each of those loads returns its input word's initial value.

**The kernel** (`text` in `Kernel.lean`, the arrival counter of FlashInfer's multi-CTA radix top-k kernel). Thread
0 of each CTA loads its CTA's input word and stores it to its partial word, then executes `fence.acq_rel.gpu`, a
relaxed GPU-scope `atom.add` of 1 on the counter, and `fence.acquire.gpu`. The thread whose atom returned `G − 1` sums
the `G` partials in index order with `add.rn.f32` from `+0` and stores the sum to the output word. Every other thread
exits.

**The limits.** The kernel simplifies its source: one thread per CTA does the work (the CTA-wide barrier and shared
flag around the arrival are dropped), there is no `cvta.to.global`, and the partial is the input itself.
-/

namespace Lachesis.LastArriver

open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.K1 (e stw ex word)
open Lachesis.K4 (ge off addr add ge_zero loop_lt addr_mod mem_word word_apart word_nodup)

set_option linter.unusedSectionVars false

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d)
include hd hℓ

/-- **The counter is safe, and the last arriver stores the sum of the partials**, for every one-dimensional launch the
contract admits whose pointers name their words (`Words`), apart (`Apart`), with the counter zero (`Zero`) and the
input written (`Filled`). Three conclusions: the program is safe (`Prog.Safe`); every admitted execution of complete
runs outputs the left fold of `add.rn.f32` over the partials, partial `j` the number CTA `j`'s load of input word `j`
returned (`Output`, `output`; `input_read` shows that number is the input word's initial value); and a complete run has
an admitted execution (`Realizable.of_safe`). -/
theorem claim (h0 : Words allocs pin G) (h1 : Words allocs ppart G) (h2 : Words allocs pctr 1)
    (h3 : Words allocs pout 1) (hdis : Apart G pin ppart pctr pout)
    (hz : Zero (launch G B D pin ppart pctr pout allocs) d pctr)
    (hin : Filled (launch G B D pin ppart pctr pout allocs) d pin G) :
    ((launch G B D pin ppart pctr pout allocs).prog d).Safe ∧
      (∀ runs, ((launch G B D pin ppart pctr pout allocs).prog d).Complete runs →
        ∀ (E : Type) (X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E),
          ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X → X.Admitted →
            Output d G B D pin ppart pctr pout allocs runs X) ∧
      ∃ runs, ((launch G B D pin ppart pctr pout allocs).prog d).Complete runs ∧
        ((launch G B D pin ppart pctr pout allocs).prog d).Met runs ∧
        ∃ (E : Type) (X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E),
          ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X ∧ X.Admitted := by
  have hs := safe hd hℓ h0 h1 h2 hdis hz hin h3
  exact ⟨hs, fun _ hc _ _ hx hadm => output hd hℓ h0 h1 h2 hdis hz hc hx hadm,
    let ⟨rs,h,hr,hx⟩ := Realizable.of_safe hd hs decoded rfl; ⟨rs,h,hr.2.1,hx⟩⟩

#print axioms claim

end Lachesis.LastArriver
