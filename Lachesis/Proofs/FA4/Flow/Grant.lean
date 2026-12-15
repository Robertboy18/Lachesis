import Proofs.FA4.Grant
import Proofs.Kit.Flow.Return
import Proofs.FA4.Point

/-! # The allocator operations at a checked path position -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

theorem allocator_effects {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ} {v : State}
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hf : v.fault = false) :
    let e := (ℓ.prog d).env t
    (Seen e v (some ⟨.alloc,[1024+280,512]⟩) →
      (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' → v'.fault = false → Grant e v t.1 r) ∧
    (Seen e v (some ⟨.relinquish,[]⟩) →
      (∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' → v'.fault = false → GiveUp e v t.1 r) ∧
    (∀ x, Seen e v (some ⟨.dealloc,[x,512]⟩) →
      (x = 0 → ∃ r v', Valid e v r v') ∧ ∀ r v', Valid e v r v' →
        Free e v t.1 x r ∨ (v'.fault = true ∧
          ∃ ins, r = ⟨[[.meet (.meet t.1 (t.2.val/32) v.meets) ⟨v.pc,Nat.pair 512 x⟩ ins]],[]⟩)) := by
  intro e
  obtain ⟨alloc, relinquish, dealloc⟩ := allocator_steps hd hc t.1 t.2 v
  refine ⟨?_, ?_, fun x => ?_⟩
  all_goals
    rintro ⟨i, ds, ⟨g, hcode, hguard⟩, args, data, hp, hargs, -⟩
    fun_cases port i <;> simp only [port] at hp
    all_goals try split at hp
    all_goals simp only [Option.some.injEq, Port.mk.injEq, reduceCtorEq, true_and, false_and] at hp
    all_goals obtain ⟨rfl, -, -⟩ := hp
  next a n =>
    have hget := (mapM_getElem? hargs).2
    obtain ⟨hcan, hgrant⟩ := alloc a n (hget 0) (hget 1)
    exact ⟨hcan.valid hcode hguard hf, fun r v' h hv' => (hgrant r v' (took hcode hguard hf h) hv').2.2⟩
  next =>
    obtain ⟨hcan, hgive⟩ := relinquish
    exact ⟨hcan.valid hcode hguard hf, fun r v' h hv' => (hgive r v' (took hcode hguard hf h) hv').2.2⟩
  next a n =>
    have hget := (mapM_getElem? hargs).2
    have ha : v.val e a = some x := hget 0
    have hn : v.val e n = some 512 := hget 1
    obtain ⟨hcan, hfree⟩ := dealloc a n x ha hn
    refine ⟨fun hx => (hcan hx).valid hcode hguard hf, ?_⟩
    intro r v' h
    have ht := took hcode hguard hf h
    by_cases hv' : v'.fault = false
    · exact .inl (hfree r v' ht hv').2.2
    · obtain ⟨⟨mt, w, u⟩, hstep⟩ := ht
      have halloc : e.alloc = some (.alloc t.1) := rfl
      have hunits : nUnits 512 = some 16 := by decide
      simp only [Instr.step, ha, hn, hunits, halloc, Option.bind_eq_bind, Option.bind_some] at hstep
      obtain ⟨_, _, hmeet⟩ := tcStep_cases hstep
      rcases hmeet with ⟨_, _, rfl⟩ | ⟨_, hr, rfl⟩
      · exact (hv' hf).elim
      · exact .inr ⟨rfl, mt.1, hr⟩

end Lachesis.FA4
