import Proofs.Small.T04.Kernel

/-!
# t04's progress: a valid step at every line

`Proofs/Small/T04/Kernel.lean` gives the kernel's thread (one invariant per line, `ann`), its launch and two facts, `ends` and
`no_fault`. The other three, for the same launches, rest on this file's `progress`:
* `defined` (`Out.lean`): no thread is ever stuck (`¬Prog.Undefined`): every annotated state not exited has a
  valid step (`progress`), a failed meeting excluded by `Prog.Met` (`Lachesis.sites`) and the global accesses'
  addresses inside their allocations (`Buffers`, the parameters' loads returning the arguments, `T04.arg_of`);
* `output` (`Out.lean`): in every admitted execution of complete runs, thread 0 of CTA `c` stores to the output's
  element `c` the tree's value (`tree`, a recursion over the rounds with the model's own `add.rn.f32`), where no
  addition gives a NaN PTX leaves open; not stated: that no other write of the element follows;
* `realizable` (`Theorem.lean`): complete runs meeting their instances with an admitted execution exist
  (`Finish.realizable`, at the round order).
-/

namespace Lachesis.T04

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## Progress -/

/-- **`bar.sync 0`'s step forward**: at a barrier's line, no fault, an instance offering the line everywhere gives
`barRec`, the thread one meeting on (`barSync_step`'s first case). -/
theorem barSync_valid {env : Env Reg Loc} {s : TState Reg}
    (hc : env.code[s.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync))
    (hf : s.fault = false) {ins : Offers} (hins : ins.all (·.site == s.pc) = true ∧ ins.all (·.arg == 0) = true) (u0 w0 u w : Val) :
    Valid env s (barRec env s.meets s.pc ins u0 w0 u w) ({ s with meets := s.meets + 1 }.adv) := by
  have hb : full.testBit env.lane.val = true := by
    rw [full, Nat.testBit_two_pow_sub_one]; exact decide_eq_true env.lane.isLt
  unfold Valid
  rw [hc]
  refine ⟨((ins, u0, w0), u, w), ?_⟩
  simp [step, hf, Guard.eval, TState.num, TState.val, Instr.step, meetStep,
    Instr.mask, full, MeetOk, ArgOk, hb, hins, barRec, syncEvs, barEvs, meetEv, TState.barId, Env.barCount]

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.ntid .x, .ctaid .x, .tid .x] params) (hw : env.window = 0)
  (hs : ∀ u < vals (.ntid .x), env.bytes (.sp .shared) 4 4 (1024 + 4 * u) = some (slot (vals (.ctaid .x)) u))
  (ht : vals (.tid .x) < vals (.ntid .x)) (hB : vals (.ntid .x) ≤ 1024)
include hk hD hw hs ht hB

set_option maxHeartbeats 4000000 in
/-- **Progress**: at every annotated state not exited a step is valid, its loads (the `ld.global.nc` too) reading what
`f` picks: at a
barrier's line, where no meeting failed there, `barRec` of the instance `ins k` offering the line `k` everywhere (only
those lines step by a barrier's record); at the `add.rn.f32` (line 28), to the value `sum` gives; at the global
accesses (lines 13 and 40), where their addresses name bytes. -/
theorem progress (f : List Loc → Val) (ins : Nat → Offers) (hins : ∀ k, (ins k).all (·.site == k) = true ∧ (ins k).all (·.arg == 0) = true)
    (u0 w0 u w : Val) (sum : Nat → Nat → Nat)
    (hsum : ∀ a b, (AluOp.flt .add Float.f32 1 .rn false false).gives [a, b] (sum a b) = true)
    {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s rs) (hx : ¬Exited env s)
    (hbar : s.pc = 18 ∨ s.pc = 30 → s.fault = false)
    (h13 : s.pc = 13 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 14 64 0))).isSome)
    (h40 : s.pc = 40 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 31 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r ∧ (∀ fp v, r = nc fp v → v = f fp) ∧
      (s.pc = 18 ∨ s.pc = 30 → r = barRec env (mt s) s.pc (ins s.pc) u0 w0 u w) ∧
      (s.pc ≠ 18 → s.pc ≠ 30 → r.isBar = false) ∧
      (s.pc = 28 → s' = (s.set 25 (sum (s.num env (.reg 24)) (s.num env (.reg 23)))).adv) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD hw hs
  have hp1 := bytes_p1 hk hD hw hs
  have hp2 := bytes_p2 hk hD hw hs
  have hsl := hs (vals (.tid .x)) ht
  have hz : env.bytes (.sp .shared) 4 4 (env.window + 1024) = some (slot (vals (.ctaid .x)) 0) := by
    rw [hw]; simpa using hs 0 (by omega)
  have hup : ∀ j, vals (.tid .x) < σ (vals (.ntid .x)) j →
      env.bytes (.sp .shared) 4 4 (1024 + 4 * (vals (.tid .x) + σ (vals (.ntid .x)) j)) = some (slot (vals (.ctaid .x)) (vals (.tid .x) + σ (vals (.ntid .x)) j)) :=
    fun j hj => hs _ (by have := σ_le (vals (.ntid .x)) j; omega)
  have hlen := code_len hk hD
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle hbar h13 h40
  rw [hpc]
  have hk43 : k < 43 := by
    by_contra h; exact hx (List.getElem?_eq_none_iff.2 (by omega))
  by_cases hb : k = 18 ∨ k = 30
  · have hf := hbar hb
    have hc : env.code[s.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync) := by
      rw [hcode, hpc]; rcases hb with rfl | rfl <;> rfl
    refine ⟨_, _, barSync_valid hc hf (hpc ▸ hins k) u0 w0 u w, by simp [ReadsBy, barRec], by simp [nc, barRec],
      fun _ => by rw [hpc],
      fun h1 h2 => by rcases hb with rfl | rfl <;> simp_all, fun h => by rcases hb with rfl | rfl <;> simp at h⟩
  have hn18 : k ≠ 18 := fun h => hb (.inl h)
  have hn30 : k ≠ 30 := fun h => hb (.inr h)
  by_cases h28 : k = 28
  · subst h28
    simp only [ann] at hA
    obtain ⟨hf, q1, W, xs, a, b, na, nb, -, -, -, -, -, -, -, -, -, h23, h24, -⟩ := hA
    refine ⟨⟨[], []⟩, (s.set 25 (sum (s.num env (.reg 24)) (s.num env (.reg 23)))).adv, ?_, by simp [ReadsBy],
      by simp [nc], fun h => by omega, fun _ _ => rfl, fun _ => rfl⟩
    unfold Valid
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, body]
    refine ⟨sum nb na, ?_⟩
    simp [step, hf, Guard.eval, Instr.step, TState.num, TState.val, h23, h24,
      AluOp.arity, Float.Arith.arity, hsum]
  suffices h : ∃ r s', Valid env s r s' ∧ ReadsBy f r ∧ r.isBar = false ∧ ∀ fp v, r = nc fp v → v = f fp by
    obtain ⟨r, s', hv, hr, hbr, hnc⟩ := h
    exact ⟨r, s', hv, hr, hnc, fun h => (hb h).elim, fun _ _ => hbr, fun h => (h28 h).elim⟩
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals try (exact absurd rfl ‹_›)
  all_goals kprog hcode hpc (fun r => ReadsBy f r ∧ r.isBar = false ∧ ∀ fp v, r = nc fp v → v = f fp)
                [A, ann, Exited, body, pre, e, ld, st, nc, ex, K, First, Round0, Start, part, Fin0, StepOut.isBar,
                 addr_slot (ht.trans_le hB), shr_B hB, shr_σ hB, shl_σ hB, addr_up (ht.trans_le hB) hB, disp_slot (ht.trans_le hB), disp_up (ht.trans_le hB) hB, geσ (ht.trans_le hB) hB,
                 eqσ hB, neσ hB, ne_t (ht.trans_le hB), setp_eq_00, setp_ne_00]

end Thread

end Lachesis.T04
