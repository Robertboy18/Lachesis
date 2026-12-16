import Proofs.FA4.Flow.Variables

namespace Lachesis.FA4.Cut

open Lachesis.Front Lachesis.Flow

private theorem cast_word (z : Int) : (ofInt 32 z : Int) = z % 2 ^ 32 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

private theorem word_lt (z : Int) : ofInt 32 z < 2 ^ 32 := by
  have := cast_word z
  omega

theorem signed_word {z : Int} (h : -(2 ^ 31) ≤ z ∧ z < 2 ^ 31) :
    toInt 32 (ofInt 32 z) = z := by
  simp only [toInt, Nat.mod_eq_of_lt (word_lt z), show 32 - 1 = 31 by decide]
  have := cast_word z
  split <;> omega

theorem add_words (a b : Int) :
    (ofInt 32 a + ofInt 32 b) % 2 ^ 32 = ofInt 32 (a + b) := by
  apply Int.ofNat_inj.mp
  push_cast [cast_word]
  exact (Int.add_emod ..).symm

private theorem apply_setp (cmp : Cmp) (sg : Bool) (a b : Nat) :
    (AluOp.setp cmp 32 sg).apply [a, b] = (cmp.on 32 sg a b).toNat := by
  simp only [AluOp.apply]
  cases cmp.on 32 sg a b <;> rfl

private theorem unsigned_ne {a b : Int} (ha : -(2 ^ 31) ≤ a ∧ a < 2 ^ 31)
    (hb : -(2 ^ 31) ≤ b ∧ b < 2 ^ 31) :
    Cmp.ne.on 32 false (ofInt 32 a) (ofInt 32 b) = decide (a ≠ b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Cmp.on, Bool.false_eq_true, ite_false, Cmp.test, Nat.mod_eq_of_lt (word_lt a),
    Nat.mod_eq_of_lt (word_lt b), bne_iff_ne, decide_eq_true_eq]
  apply not_congr (Int.ofNat_inj.trans ?_)
  exact ⟨fun h => by
    simpa only [signed_word ha, signed_word hb] using congrArg (toInt 32) h, congrArg (ofInt 32)⟩

theorem key_rules (ℓ : KLaunch) (base c i j : Nat) :
    Rules.Correct (env ℓ base c i j) (keyRules (decide (keys ℓ = 1))) ∧
    (0 < j → j < keys ℓ → Rules.Correct (env ℓ base c i j) (loopRules (decide (j+1 < keys ℓ)))) ∧
    (j+1 < keys ℓ → ∀ x, ((nextKey (decide (j = 0))) x).eval (env ℓ base c i j) =
      env ℓ base c i (j+1) x) := by
  let ρ := env ℓ base c i j
  have hblocks := keyBlocks_range ℓ
  have hkeys := keys_range ℓ
  have hraw : raw.eval ρ = ofInt 32 (keyBlocks ℓ) := rfl
  have hkm1 : km1.eval ρ = ofInt 32 (keyBlocks ℓ - 1) := by
    change (ofInt 32 (keyBlocks ℓ) + 4294967295) % 2 ^ 32 = _
    rw [show (4294967295 : Nat) = ofInt 32 (-1) from rfl, add_words, ← Int.sub_eq_add_neg]
  have forward (hj : 0 < j) (hb : j < keys ℓ) : (inc (.var 4)).eval ρ = j := by
    change (j - 1 + 1) % 2 ^ 32 = j
    rw [Nat.sub_add_cancel hj, Nat.mod_eq_of_lt (by omega)]
  have reverse (hj : 0 < j) : (inc (.var 5)).eval ρ = ofInt 32 ((j : Int) - keyBlocks ℓ) := by
    change (ofInt 32 (↑(j - 1 : Nat) - keyBlocks ℓ) + ofInt 32 1) % 2 ^ 32 = _
    rw [add_words]
    exact congrArg (ofInt 32) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · change Rules.Correct ρ _
    have hraw' := signed_word (z := keyBlocks ℓ) (by omega)
    have hkm1' := signed_word (z := keyBlocks ℓ - 1) (by omega)
    have hsingle : keyBlocks ℓ < 2 ↔ keys ℓ = 1 := by unfold keys; omega
    have hsingle' : keyBlocks ℓ - 1 < 1 ↔ keys ℓ = 1 := by omega
    simp only [Rules.Correct, keyRules, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    refine ⟨(count_keys (arg ℓ 1 0 4) (ρ := ρ) (x := paramTerm 524288 0 4) ?_
      (Nat.mod_lt _ (by decide : 0 < 256^4))).trans hraw.symm, ?_, ?_⟩
    · simp [ρ, env, paramWord]
    · simp only [Term.eval, hraw, apply_setp, Cmp.on, ite_true, Cmp.test, hraw',
        show toInt 32 2 = 2 from rfl, hsingle]
    · simp only [Term.eval, hkm1, apply_setp, Cmp.on, ite_true, Cmp.test, hkm1',
        show toInt 32 1 = 1 from rfl, hsingle']
  · intro hj hb
    change Rules.Correct ρ _
    have hk : (keys ℓ : Int) = keyBlocks ℓ := by
      change j < max 1 (keyBlocks ℓ).toNat at hb
      unfold keys
      omega
    have hf : (inc (.var 4)).eval ρ = ofInt 32 (j : Int) := by
      rw [forward hj hb, ofInt_natCast, Nat.mod_eq_of_lt (by omega)]
    simp only [Rules.Correct, loopRules, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, Term.eval, apply_setp, hf, hkm1, reverse hj]
    rw [show (4294967295 : Nat) = ofInt 32 (-1) from rfl]
    constructor <;> rw [unsigned_ne (by omega) (by omega)] <;> apply congrArg Bool.toNat
    all_goals
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
  · intro hj x
    by_cases hx : x < 1024
    · unfold nextKey
      split
      · by_cases hz : j = 0
        · simp [hz, Term.eval, env, valuation, vars]
        · simpa [hz, ρ, env, valuation, vars] using forward (by omega) (by omega)
      · by_cases hz : j = 0
        · subst j
          simp only [decide_eq_true_eq, eq_self, ite_true]
          change ofInt 32 (-(ofInt 32 (keyBlocks ℓ) : Int)) = ofInt 32 (0 - keyBlocks ℓ)
          rw [cast_word, Int.zero_sub]
          simpa only [ofInt, Int.zero_sub, Int.zero_emod] using
            congrArg Int.toNat (Int.sub_emod 0 (keyBlocks ℓ) (2 ^ 32)).symm
        · simpa [hz, ρ, env, valuation, vars] using reverse (by omega)
      · simp only [Term.eval, env, valuation, ite_eq_left hx]
        unfold vars
        split
        case h_5 => exact False.elim ((show (4 : Nat) ≠ 4 by assumption) rfl)
        case h_6 => exact False.elim ((show (5 : Nat) ≠ 5 by assumption) rfl)
        all_goals rfl
    · have he : nextKey (decide (j = 0)) x = .var x := by
        unfold nextKey
        split <;> first | omega | rfl
      simp only [he, Term.eval, env, valuation, ite_eq_right hx]

end Lachesis.FA4.Cut
