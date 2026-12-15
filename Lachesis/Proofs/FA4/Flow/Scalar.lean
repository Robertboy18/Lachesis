import Proofs.FA4.Scalar
import Proofs.FA4.Flow.Reply

/-! # Scalar operands at an active instruction, including the base loaded at PC 559 -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

private theorem seen_load {e : Env Reg Loc} {v : State} {n : Nat}
    (h : Seen e v (some ⟨.load (.sp .shared) 4 1, [n]⟩)) :
    ∃ a dst, Fired e v (.ld .weak (.sp .shared) 4 [dst] a) ∧ v.val e a = some n := by
  obtain ⟨i, ds, hfire, args, data, hp, ha, -⟩ := h
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals simp only [Option.some.injEq, Port.mk.injEq, Tag.load.injEq, reduceCtorEq, false_and] at hp
  obtain ⟨⟨rfl, rfl, hlen⟩, rfl, -, rfl⟩ := hp
  obtain ⟨dst, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨_, dst, hfire, by simpa [Option.bind_eq_some_iff] using ha⟩

private theorem seen_store {e : Env Reg Loc} {v : State} {sp : Space} {n : Nat}
    (h : Seen e v (some ⟨.store sp 4 1, [n]⟩)) :
    ∃ a x, Fired e v (.st .weak (.sp sp) 4 a [x]) ∧ v.val e a = some n ∧ (v.val e x).isSome := by
  obtain ⟨i, ds, hfire, args, data, hp, ha, hx⟩ := h
  fun_cases port i <;> simp only [port] at hp
  all_goals try split at hp
  all_goals simp only [Option.some.injEq, Port.mk.injEq, Tag.store.injEq, reduceCtorEq, false_and] at hp
  obtain ⟨⟨rfl, rfl, hlen⟩, rfl, rfl, -⟩ := hp
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  exact ⟨_, x, hfire, by simpa [Option.bind_eq_some_iff] using ha,
    by simpa [Option.isSome_bind, Option.any_true] using hx⟩

theorem scalar_effects {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {v : State}
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hf : v.fault = false) :
    let e := (ℓ.prog d).env t
    (∀ n, n % 4 = 0 → n+4 ≤ 232448 → Seen e v (some ⟨.load (.sp .shared) 4 1,[1024+n]⟩) →
      (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' →
        ∃ u y, r = ⟨[[.acc ⟨four t.1 n,.read .weak .ret u⟩]], []⟩ ∧ Loaded 4 u y ∧
          (v.pc = 559 → v'.regs 458 = some y)) ∧
    (∀ n, n % 4 = 0 → n+4 ≤ 232448 → Seen e v (some ⟨.store .shared 4 1,[1024+n]⟩) →
      (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' →
        ∃ u, r = ⟨[[.acc ⟨four t.1 n,.write .weak u⟩]], []⟩) ∧
    (∀ i k, i < tiles ℓ → k < 256 → 256 * query ℓ i + k < seqQ ℓ →
      Seen e v (some ⟨.store .global 4 1,[lseAt ℓ (256 * query ℓ i+k) (head ℓ i) (batch ℓ i)]⟩) →
      (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' → LseWrite ℓ d i k r) := by
  intro e
  obtain ⟨load, store, lse⟩ := scalar_steps hd hc t.1 t.2 v
  refine ⟨?_, ?_, ?_⟩
  · intro n hal hbound hseen
    obtain ⟨a, dst, ⟨g, hcode, hg⟩, ha⟩ := seen_load hseen
    obtain ⟨hcan, hstep⟩ := load a n dst hal hbound ha
    refine ⟨hcan.valid hcode hg hf, fun r v' hv => ?_⟩
    obtain ⟨u, y, hr, hy, hdst⟩ := hstep r v' (took hcode hg hf hv)
    refine ⟨u, y, hr, hy, fun hpc => ?_⟩
    change d.body[v.pc]? = some (g, .ld .weak (.sp .shared) 4 [dst] a) at hcode
    rw [hpc, address_line hd] at hcode
    have he := (Prod.mk.inj (Option.some.inj hcode)).2
    cases he
    exact hdst
  · intro n hal hbound hseen
    obtain ⟨a, x, ⟨_, hcode, hg⟩, ha, hx⟩ := seen_store hseen
    obtain ⟨hcan, hstep⟩ := store a x n hal hbound ha hx
    exact ⟨hcan.valid hcode hg hf, fun r v' hv => hstep r v' (took hcode hg hf hv)⟩
  · intro i k hi hk hrow hseen
    obtain ⟨a, x, ⟨_, hcode, hg⟩, ha, hx⟩ := seen_store hseen
    obtain ⟨hcan, hstep⟩ := lse a x i k hi hk hrow ha hx
    exact ⟨hcan.valid hcode hg hf, fun r v' hv => hstep r v' (took hcode hg hf hv)⟩

end Lachesis.FA4
