import Proofs.FA4Clc.Output.Visits
import Proofs.FA4Clc.Steer.Counts
import Proofs.FA4.Flow.KeyRules

/-! # The signed instructions that bound the causal loops -/

namespace Lachesis.FA4Clc.Proof.Work

open Front Flow Flow.Barriers.Walk
open FA4 (arg)

variable {ℓ : KLaunch}

theorem end_word (ρ : Valuation) (q k b r : Nat)
    (hq : (param 0).eval ρ = q) (hk : (param 1).eval ρ = k) (hb : (param 14).eval ρ = b)
    (hr : r < b) (hw : b*256 ≤ 2^31) :
    (endAt (.lit r)).eval ρ = ofInt 32 ((k:Int)-q+256*((b-1-r:Nat)+1:Int)) := by
  simp only [endAt,add,sub,Term.eval,hq,hk,hb]
  change (ofInt 32 ((k:Int)-q) + (ofInt 32 ((b:Int)-r) <<< 8) % 2^32) % 2^32 = _
  have hr' : ofInt 32 ((b:Int)-r) = b-r := by
    rw [← Int.natCast_sub hr.le,ofInt_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [hr',Nat.shiftLeft_eq,← ofInt_natCast 32 ((b-r)*2^8),FA4.Cut.add_words]
  congr 1
  omega

theorem nominal_word (ρ : Valuation) (k n : Nat)
    (hk : (param 1).eval ρ = k) (hk' : k < 2^32) (hn : n < 2^32) :
    toInt 32 ((raw (.lit n)).eval ρ) = min ((toInt 32 k+127)/128) ((toInt 32 n+127)/128) := by
  have hkey := FA4.count_keys k hk hk'
  have hstop := FA4.count_keys n (ρ:=ρ) (x:=.lit n) rfl hn
  have rounded (n : Nat) :
      toInt 32 (ofInt 32 ((toInt 32 n+127)/128)) = (toInt 32 n+127)/128 :=
    FA4.Cut.signed_word (by unfold toInt; split <;> omega)
  change toInt 32 ((AluOp.min 32 true).apply
    [(FA4.countKeys (param 1)).eval ρ,(FA4.countKeys (.lit n)).eval ρ]) = _
  rw [signed_min,hkey,hstop,rounded,rounded]

end Lachesis.FA4Clc.Proof.Work
