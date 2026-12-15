import Proofs.Small.K2.Theorem

/-!
# `kernels/k2-loop-exit.neg.ptx`, refuted from its text for every 1-D launch

The twin of `k2-loop-exit` with `setp.ge.u32` for `setp.gt.u32`: the loop exits once the count reaches `v`, so the
store writes `max v 1` (not stated here), never `v + 1`. Its code is `K2.body .ge`, so `K2`'s thread and launch layers are its own; what is
the twin's is the comparison's arithmetic (`passed_ge`, `twin_count`): its passed tests keep the count below the loaded
value, so the count never wraps.

**The theorems**, for the code `decodeKernelText` gives the file's text and every 1-D launch the contract admits whose
second argument points to a 4-byte-aligned word inside an allocation, and whose first argument `v` is neither 0 (for
`v = 0` the twin and the kernel agree: both store 1) nor `2^32 − 1` (`v + 1 < 2^32`; there `v + 1` is not a 32-bit
value, so no 32-bit store writes it and the claim says nothing):
* `neg_store`: every admitted execution of every complete run is race-free, and no write of the word writes `v + 1`;
* `refuted`: a complete run with an admitted execution exists, in which no write of the word writes `v + 1`.
-/

namespace Lachesis.K2Neg

open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.K1 (launch word)
open Lachesis.K2 (body params p0 p1 ld0 ld1 pre cnt test Passed recs0 ann post N pos0 len_le threads
  plain init_p0 init_p1 v_lt read_v)

set_option linter.unusedSectionVars false

/-- The file's text. -/
def text : String := include_str "../../../../kernels/k2-loop-exit.neg.ptx"

/-- **The decode, from the file's text**: `K2`'s code with `setp.ge` for `setp.gt`. -/
theorem decoded : checkText text (body .ge) [.ctaid .x, .tid .x] params = true := by native_decide

theorem ge_zero {m n0 : Nat} : test .ge m n0 = 0 ↔ cnt m < n0 % 2 ^ 32 := by
  have hc : cnt m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [test, AluOp.apply, Cmp.on, Cmp.test, Nat.mod_eq_of_lt hc]
  simp; omega

/-- The twin's passed tests keep its count below the loaded value. -/
theorem passed_ge {m n0 : Nat} (hn : n0 < 2 ^ 32) (hm : Passed .ge m n0) : m = 0 ∨ m < n0 := by
  by_contra h
  have := ge_zero.1 (hm (n0 - 1) (by omega))
  simp only [cnt] at this; rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)] at this; omega

/-- The twin's count where it exits: the loop ran `n0 − 1` times (none for `n0 = 0`), the count not wrapping. -/
theorem twin_count {m n0 : Nat} (hn : n0 < 2 ^ 32) (hg : test .ge m n0 ≠ 0) (hm : Passed .ge m n0) :
    m = n0 - 1 ∧ cnt m = 1 + m := by
  have hm' := passed_ge hn hm
  have hgt : ¬cnt m < n0 := fun h => hg (ge_zero.2 (by rwa [Nat.mod_eq_of_lt hn]))
  have h3 : cnt m = 1 + m := Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, h3⟩

/-! ## The theorems -/

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
  (hℓ : (launch G B v p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
  (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0)
include hd hℓ hA hp ho hal

/-- **`k2-loop-exit.neg` fails the kernel's property, for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`), with `0 < v` and `v + 1 < 2^32`**: every
admitted execution of every complete run is race-free, and no write of the word writes `v + 1`. -/
theorem neg_store (hv0 : 0 < v) (hv1 : v + 1 < 2 ^ 32)
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Race ∧ ¬∃ st, X.Writes st ∧ X.fp st = word a off ∧ X.wv st = .num (v + 1) := by
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hv := v_lt hD hℓ
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, m, ls, hn0, -, hg, hm, -, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  -- the value load returns `v`, so the loop ran `v − 1` times and the store writes `v`
  have hnv : n0 = v := read_v hD hG hB hG0 hB0 hv (hc.valid) hx hadm
    (th := KLaunch.th0 hG0 hB0) (by rw [hr]; simp [recs0, pre]) hn0
  rw [hnv] at hg hm
  obtain ⟨hmv, hcm⟩ := twin_count hv hg hm
  obtain ⟨st, -, -, -, -, hwv, -, honly⟩ := Solo.write_only hx hs hadm (i := 11 + 4 * m) (fp := ls)
    (n := cnt m % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp) (by rw [hr, pos0]; simp +contextual)
  refine ⟨Solo.not_race hx hs, fun ⟨st', hw, hfp, hwv'⟩ => ?_⟩
  by_cases hi : X.IsInit st'
  · obtain ⟨l, x, h⟩ := hi; have := congrArg List.length hfp; simp [Exec.fp, h, word] at this
  · rw [honly st' hw hi, hwv, hcm, hmv] at hwv'
    simp at hwv' hv; omega

#print axioms neg_store

/-- **`k2-loop-exit.neg` is refuted, for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`), with `0 < v` and `v + 1 < 2^32`**: a complete run of every
thread (thread `(0, 0)` loads `v` and `p`, iterates `v − 1` times and stores `v` to the word, every other thread
exits), meeting no warp instance, has an admitted execution (`Real.X`), in which no write of the word writes
`v + 1`. -/
theorem refuted (hv0 : 0 < v) (hv1 : v + 1 < 2 ^ 32) : ∃ runs, ((launch G B v p allocs).prog d).Complete runs ∧
    ((launch G B v p allocs).prog d).Met runs ∧
    ∃ (E : Type) (X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E),
      ((launch G B v p allocs).prog d).Executes runs X ∧ X.Admitted ∧
      ¬∃ st, X.Writes st ∧ X.fp st = word a off ∧ X.wv st = .num (v + 1) := by
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hv := v_lt hD hℓ
  have hp64 : p < 2 ^ 64 := by
    obtain ⟨-, -, -, -, hbelow, -, -⟩ := hℓ; have := hbelow A' (List.mem_of_getElem? hA); omega
  have hf0 : (launch G B v p allocs).inits d p0 = .num v := KLaunch.inits_eq (init_p0 hD) (by simpa [p0] using hv)
  have hf1 : (launch G B v p allocs).inits d p1 = .num p := KLaunch.inits_eq (init_p1 hD) (by simpa [p1] using hp64)
  -- every thread runs to its exit, its loads reading `v` and `p`
  obtain ⟨runs, hc, hq⟩ := KLaunch.choose_runs (ℓ := launch G B v p allocs) (Q := ReadsBy ((launch G B v p allocs).inits d)) fun th => by
    have hb := ((threads hD).th_inv hG hB th).run_bound (N := N v) (B := 13 + 4 * v)
      (len_le fun _ _ hn h => by rcases passed_ge (by omega) h with h | h <;> omega)
    obtain ⟨rs, s, g, hxs, -, hq⟩ := hb.exists_complete (ReadsBy ((launch G B v p allocs).inits d))
      (fun rs hq u n0 hu hn0 => by
        obtain rfl : u = .num v := (hq _ hu p0 u rfl).trans hf0
        simp [Loaded] at hn0; omega)
      fun s rs hAs hq hxs => (threads hD).th_progress hG hB th _ hAs hxs fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann] at hA'
        obtain ⟨-, -, u, w, n0, n1, m, -, hn1, -, -, -, h10, rfl⟩ := hA'
        obtain rfl : w = .num p := (hq (ld1 w) (by simp) p1 w rfl).trans hf1
        have : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
        rw [num_disp h10, this, Nat.mod_eq_of_lt hp64]; simp [KLaunch.elem_bytes hD hℓ hA hp ho hal (by decide)]
    exact ⟨rs, s, g, hxs, hq⟩
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, m, ls, -, -, -, -, -, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  have hmem : ∀ r ∈ recs0 u w m ls, ReadsBy ((launch G B v p allocs).inits d) r := hr ▸ hq _
  obtain rfl : u = .num v := (hmem (ld0 u) (by simp [recs0, pre]) p0 u rfl).trans hf0
  obtain rfl : w = .num p := (hmem (ld1 w) (by simp [recs0, post]) p1 w rfl).trans hf1
  have hadm := Real.solo_admitted hs fun i fp u hm => by
    rw [hr, pos0] at hm; simp at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual +arith, by simp [p0],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p0 hD), hf0.symm⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual +arith, by simp [p1],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p1 hD), hf1.symm⟩
  have hx := Real.executes (P := (launch G B v p allocs).prog d) fun t r hr => StepOut.Closed.of_nil (hs.plain t r hr).1
  exact ⟨runs, hc, KLaunch.met_plain hs.plain, _, _, hx, hadm, (neg_store hd hℓ hA hp ho hal hv0 hv1 hc hx hadm).2⟩

#print axioms refuted

end Thm

end Lachesis.K2Neg
