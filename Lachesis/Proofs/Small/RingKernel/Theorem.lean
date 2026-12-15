import Proofs.Small.RingKernel.Ends
import Proofs.Kit.Realizable

/-!
# A two-slot mbarrier ring over any `.u32` number of rounds: safe, and every reader sums every round

**What is proved** (`claim`). Take any launch of one CTA with a one-dimensional block of `B` threads, `2 ≤ B`, that the
contract admits, whose output pointer names `B` 4-byte-aligned words inside an allocation, and any round count `n`
(a `.u32`). The kernel is safe (`Prog.Safe`: no admitted execution races, faults or hangs, under fair scheduling,
D-FAIR). In every admitted execution of
complete runs, each reader (every thread but thread 0) stores `(0 + 1 + … + (n − 1)) mod 2³²` to its output word, and
that store is the word's last write and its only one besides the initial value. A complete run with an admitted
execution exists, so this is not vacuous.

**The kernel** (`text` in `Kernel.lean`). Thread 0 initializes two `full` mbarriers of count 1 and two `empty`
mbarriers of count `%ntid.x − 1`, and the CTA meets at `bar.sync 0`. Round `r < n` uses slot `r mod 2`: thread 0 waits
on `empty[r mod 2]`, stores `r` to the slot and arrives on `full[r mod 2]`; every other thread waits on
`full[r mod 2]`, adds the slot to its sum and arrives on `empty[r mod 2]`. Each wait is a `try_wait.parity` retry loop
on the parity of that slot's use. At the end each reader stores its sum to the output word at its `%tid.x`.

**The limits.** A two- or three-dimensional block is left out: every thread whose `%tid.x` is 0 would initialize the
mbarriers again (S:29153–29155). The proof uses D-FP, a departure from PTX: thread 0's first wait on each slot tests
parity 1 on a fresh mbarrier, which the model answers as complete, where PTX's parity names only the current or the
preceding phase (S:29895–29914); hardware tests back it (T1411, T772).
-/

namespace Lachesis.RingKernel

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

section Real

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc}
  (hB2 : 2 ≤ B) (hℓ : (launch B p n allocs).Admits d)
include hd hB2 hℓ

/-- **The ring is safe and every reader stores the sum of the rounds**, for every launch of one CTA of `B ≥ 2` threads
the contract admits whose output pointer `p` is byte `off` of an allocation, 4-byte aligned with room for the `B`
words, and every number of rounds `n`. Three conclusions: the program is safe (`Prog.Safe`); in every admitted
execution of complete runs, each thread `t` with `%tid.x ≠ 0` stores `(0 + 1 + … + (n − 1)) mod 2³²` to word `t`, and
that store is the word's last write and its only one besides the initial value (`output`); and a complete run has an
admitted execution (`Realizable.of_safe`). -/
theorem claim {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A') (hp : p = A'.base + off)
    (ho : off + 4 * B ≤ A'.size) (hal : p % 4 = 0) :
    ((launch B p n allocs).prog d).Safe ∧
      (∀ runs, ((launch B p n allocs).prog d).Complete runs →
        ∀ (E : Type) (X : Exec (ids (Th B p n allocs) Nat Nat Loc) E),
          ((launch B p n allocs).prog d).Executes runs X → X.Admitted → ∀ t : Th B p n allocs, (t.2 : Nat) ≠ 0 →
            ∃ st, X.Writes st ∧ ¬X.IsInit st ∧
              X.fp st = (List.range 4).map (fun j => .heap a (off + 4 * t.2 + j)) ∧
              X.wv st = .num ((List.range n).sum % 2 ^ 32) ∧
              (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
              ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧
      ∃ runs, ((launch B p n allocs).prog d).Complete runs ∧ ((launch B p n allocs).prog d).Met runs ∧
        ∃ (E : Type) (X : Exec (ids (Th B p n allocs) Nat Nat Loc) E),
          ((launch B p n allocs).prog d).Executes runs X ∧ X.Admitted :=
  have hs := safe hd hB2 hℓ hA hp ho hal
  ⟨hs, fun _ hc _ _ hx hadm t ht => output hd hℓ hB2 hc hx hadm hA hp ho hal t ht,
    let ⟨rs,h,hr,hx⟩ := Realizable.of_safe hd hs decoded rfl; ⟨rs,h,hr.2.1,hx⟩⟩

end Real

#print axioms claim

end Lachesis.RingKernel
