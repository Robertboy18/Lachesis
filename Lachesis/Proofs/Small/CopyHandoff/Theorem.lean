import Proofs.Small.CopyHandoff.Ends
import Proofs.Kit.Realizable

/-!
# A TMA bulk copy completing on an mbarrier: safe, and every thread reads the copied data

**What is proved** (`claim`). Take any launch of one CTA with a one-dimensional block of `B` threads that the contract
admits, whose input pointer names 16 host-written, 16-byte-aligned bytes and whose output pointer names `B`
4-byte-aligned words in another allocation. The kernel is safe (`Prog.Safe`: no admitted execution races, faults or
hangs, under fair scheduling, D-FAIR). In every admitted execution of complete runs, each thread `t` stores input word
`t mod 4` to output word `t`, and that store is the word's last write and its only one besides the initial value. A
complete run with an admitted execution exists, so this is not vacuous.

**The kernel** (`text` in `Kernel.lean`). Thread 0 initializes a shared mbarrier `flag` with count 1, and every
thread meets at `bar.sync 0`. Thread 0 then arrives on `flag` expecting 16 transaction bytes
(`mbarrier.arrive.expect_tx`) and issues a 16-byte `cp.async.bulk` from global memory into the shared buffer `slot`,
completing on `flag`. Every thread waits for `flag`'s phase 0 in a `try_wait.parity` retry loop, loads word `t mod 4`
of `slot` and stores it to its output word. A bulk copy's completion carries an implicit generic-async proxy fence
(S:20841–20843), so the loads need no proxy fence of their own. On one B300 the text ran as written, and every checked
output word was the input's (T1505).

**The limits.** The proof rests on D-INIT, a departure from PTX: the copy's completion signal on `flag` is ordered
after thread 0's `mbarrier.init` by thread 0's program order, where PTX orders that signal only after the copy's own
accesses (S:7240–7244). Tests of compiled code on the B300 back this order (T1407, T1418, T1462, T1488), so it is
provisional. Launches of more than one CTA are outside the statement. `Kernel.lean` gives the kernel's details.
-/

namespace Lachesis.CopyHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

section Real

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc}
include hd

/-- **The copy hand-off is safe and every thread stores the copied word**, for every launch of one CTA the contract
admits whose input pointer `src` is byte `oi` of allocation `ai`, 16-byte aligned, with 16 host-written bytes, and
whose output pointer `dst` is byte `oo` of another allocation `ao`, 4-byte aligned with room for the `B` words. Three
conclusions: the program is safe (`Prog.Safe`); in every admitted execution of complete runs, each thread `t` stores
to its output word a value whose bytes are input word `t % 4`'s initial bytes, and that store is the word's last write
and its only one besides the initial value (`output`); and a complete run has an admitted execution
(`Realizable.of_safe`). -/
theorem claim (hℓ : (launch B src dst allocs).Admits d) {ai ao oi oo : Nat} {Ai Ao : Alloc}
    (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size) (hsal : src % 16 = 0)
    (hin : ∀ i < 16, ∃ x < 256, (launch B src dst allocs).init d (.heap ai (oi + i)) = .num x)
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0)
    (hne : ai ≠ ao) :
    ((launch B src dst allocs).prog d).Safe ∧
      (∀ runs, ((launch B src dst allocs).prog d).Complete runs →
        ∀ (E : Type) (X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E),
          ((launch B src dst allocs).prog d).Executes runs X → X.Admitted → ∀ t : Th B src dst allocs,
            ∃ st n, X.ev st = .own t (t, 15 + off t.2) 0
                (.acc ⟨((List.range 4).map fun j => .heap ao (oo + 4 * t.2 + j)), .write .weak n⟩) ∧
              (∀ j < 4, (launch B src dst allocs).init d (.heap ai (oi + 4 * (t.2 % 4) + j)) =
                .num (n / 256 ^ j % 256)) ∧
              (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
              ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧
      ∃ runs, ((launch B src dst allocs).prog d).Complete runs ∧ ((launch B src dst allocs).prog d).Met runs ∧
        ∃ (E : Type) (X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E),
          ((launch B src dst allocs).prog d).Executes runs X ∧ X.Admitted := by
  have hin' : ∀ i < 16, (launch B src dst allocs).init d (.heap ai (oi + i)) ≠ .leftover :=
    fun i hi h => by obtain ⟨x, -, hx⟩ := hin i hi; rw [hx] at h; cases h
  have hs := safe hd hℓ hAi hsrc hoi hsal hin' hAo hdst hoo hdal
  exact ⟨hs, fun _ hc _ _ hx hadm t => output hd hℓ hAi hsrc hoi hsal hin hAo hdst hoo hdal hne hc hx hadm t,
    let ⟨rs,h,hr,hx⟩ := Realizable.of_safe hd hs decoded rfl; ⟨rs,h,hr.2.1,hx⟩⟩

end Real

end Lachesis.CopyHandoff

#print axioms Lachesis.CopyHandoff.claim
