import Proofs.FA4.Flow.Variables
import Proofs.FA4.Output

namespace Lachesis.FA4.Cut

open Lachesis.Front Lachesis.Flow

theorem rowTerms {ℓ : KLaunch} {ρ : Valuation} {q h b k r : Nat}
    (hq : 256*q+255 < 2^31) (hh : h < 2^31) (hb : b < 2^31)
    (hparam : ∀ a s, (paramTerm a 0 s).eval ρ = paramWord ℓ a 0 s)
    (hquery : ρ 6 = q) (hhead : ρ 7 = h) (hbatch : ρ 8 = b)
    (fits : ∀ n < seqQ ℓ, lseAt ℓ n h b + 4 ≤ 2^64) (hk : k < 2) (hr : r < 128) :
    let row := 256*q + (128*k+r)
    (∀ u < 2, ((oTerms k u).map (Term.eval ρ)).map (toInt 32) = outputCoords q h b k u) ∧
    ((skipRow k r).eval ρ = 0 ∨ (skipRow k r).eval ρ = 1) ∧
    ((skipRow k r).eval ρ = 0 → row < seqQ ℓ ∧ (lseTerm k r).eval ρ = lseAt ℓ row h b) := by
  dsimp only
  have hbase : rowBase.eval ρ = 256 * q := by
    change (ρ 6 <<< 8) % 2^32 = _
    rw [hquery]
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : q * 2^8 < 2^32)]
    exact Nat.mul_comm ..
  have signed (n : Nat) (hn : n < 2^31) : toInt 32 n = (n : Int) := by
    simp only [toInt, Nat.mod_eq_of_lt (by omega : n < 2^32), show 32 - 1 = 31 by decide,
      ite_eq_left hn]
  have lowByte (n : Nat) (hn : n < 2^8) : (256 * q ||| n) = 256 * q + n :=
    (Nat.two_pow_add_eq_or_of_lt hn _).symm
  refine ⟨?_, ?_⟩
  · intro u hu
    have ho : (if k = 0 then rowBase else .binary (.or 32) rowBase (.lit 128)).eval ρ =
        256 * q + 128 * k := by
      split
      · next hz => simp [hz, hbase]
      · have hk1 : k = 1 := by omega
        simp only [Term.eval, hbase, AluOp.apply, lowByte 128 (by decide),
          Nat.mod_eq_of_lt (by omega : 256 * q + 128 < 2^32), hk1, Nat.mul_one]
    simp only [oTerms, List.map_cons, List.map_nil, ho, hhead, hbatch, Term.eval, outputCoords]
    rw [signed _ (by omega : 64 * u < 2^31),
      signed _ (by omega : 256 * q + 128 * k < 2^31), signed _ hh, signed _ hb]
  · have guardEval : (skipRow k r).eval ρ =
        if toInt 32 (ofInt 32 ((seqQ ℓ : Int) - ↑(256 * q + 128 * k : Nat))) ≤ (r : Int)
        then 1 else 0 := by
      have offset (x : Int) : (ofInt 32 x + 4294967168) % 2^32 = ofInt 32 (x - 128) := by
        rw [← ofInt_natCast]
        unfold ofInt
        rw [Int.natCast_add,
          Int.toNat_of_nonneg (Int.emod_nonneg x (by decide : (2^32 : Int) ≠ 0)), Int.emod_add_emod]
        change ((x + 4294967168) % 4294967296).toNat = ((x - 128) % 4294967296).toNat
        rw [show x + 4294967168 = x - 128 + 4294967296 by omega, Int.add_emod_right]
      have seqWord : paramWord ℓ 262144 0 4 = seqQ ℓ := rfl
      have hr32 := signed _ (by omega : r < 2^31)
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
        simp only [skipRow, Nat.one_ne_zero, ↓reduceIte, Term.eval, hparam, seqWord, hbase,
          AluOp.apply, offset, Cmp.on, Cmp.test, decide_eq_true_eq, hr32,
          Nat.mul_zero, Nat.add_zero, Nat.mul_one, Int.natCast_add, Int.sub_sub]
      rfl
    rw [guardEval]
    split
    · exact ⟨Or.inr rfl, by simp⟩
    · next reject =>
      have hrow : 256 * q + (128 * k + r) < seqQ ℓ := by
        have top : seqQ ℓ < 2^32 := Nat.mod_lt _ (by decide : 0 < 256^4)
        simpa only [Nat.add_assoc] using lse_rows top (by omega : 256*q + 256 ≤ 2^31)
          hr (by omega : 128*k = 0 ∨ 128*k = 128) (not_le.mp reject)
      refine ⟨Or.inl rfl, fun _ => ⟨hrow, ?_⟩⟩
      have widen (n : Nat) (hn : n < 2^31) : (AluOp.cvt 64 32 true).apply [n] = n := by
        change ofInt 64 (toInt 32 n) = n
        rw [signed n hn, ofInt_natCast, Nat.mod_eq_of_lt (by omega : n < 2^64)]
      have hor : (256 * q ||| r) % 2^64 = 256 * q + r := by
        rw [lowByte r (by omega), Nat.mod_eq_of_lt (by omega : 256 * q + r < 2^64)]
      have shift : Nat.min (2 % 2^32) 64 = 2 := rfl
      have disp (a : Nat) : ofInt 64 ((a : Int) + 512 * (k : Int)) = (a + 512 * k) % 2^64 :=
        ofInt_natCast 64 (a + 512 * k)
      simp only [lseTerm, Term.eval, hparam, hbase, hhead, hbatch,
        widen _ hh, widen _ hb, widen _ (by omega : 256 * q < 2^31)]
      simp only [AluOp.apply, shift, Nat.shiftLeft_eq, hor, disp, Nat.mod_add_mod,
        Nat.add_mod_mod, Nat.mod_mul_mod]
      have hbound := fits _ hrow
      rw [← Nat.mod_eq_of_lt (by omega :
        lseAt ℓ (256 * q + (128 * k + r)) h b < 2^64)]
      congr 1
      norm_num [lseAt, paramWord]
      ring

theorem rows {ℓ : KLaunch} {d : KDecoded} (hc : Contract ℓ d) {c i k r : Nat}
    (hi : i < passes ℓ c) (hk : k < 2) (hr : r < 128) (base j : Nat) :
    let ρ := env ℓ base c i j
    let w := work ℓ c i
    let row := 256 * query ℓ w + (128*k+r)
    (∀ u < 2, ((oTerms k u).map (Term.eval ρ)).map (toInt 32) = oCoords ℓ w k u) ∧
    ((skipRow k r).eval ρ = 0 ∨ (skipRow k r).eval ρ = 1) ∧
    ((skipRow k r).eval ρ = 0 → row < seqQ ℓ ∧
      (lseTerm k r).eval ρ = lseAt ℓ row (head ℓ w) (batch ℓ w)) := by
  dsimp only
  set ρ := env ℓ base c i j
  set w := work ℓ c i
  have ht : w < tiles ℓ := hc.work_lt.mpr hi
  have hq := hc.query_row w
  obtain ⟨hh, hb⟩ := hc.tile_signed ht
  have hparam (a s : Nat) : (paramTerm a 0 s).eval ρ = paramWord ℓ a 0 s :=
    eval_param ..
  exact rowTerms (ρ := ρ) hq hh hb hparam rfl rfl rfl (fun _ => hc.lse_bound ht) hk hr

end Lachesis.FA4.Cut
