import Proofs.FA4Clc.Write.Decode
import Proofs.FA4Clc.Steer.Values

/-! # Connecting control values to the decoder of the global writes -/

namespace Lachesis.FA4Clc

open Front Flow Flow.Barriers Flow.Barriers.Walk

variable {ℓ : KLaunch} {d : KDecoded} {j : Nat}

namespace Proof.Work

open Lachesis.FA4Clc.Proof.Out (Point query strip)

variable {w : Work ℓ} {t : Nat} {p : Point}

theorem param_at (v : Valuation) (k : Nat) :
    (param k).eval (valuation ℓ 262144 v) = FA4.arg ℓ k 0 4 := by
  exact Eq.trans (b:=(param k).eval (Out.env ℓ (0,0,0) 0))
    (by simp only [Out.env,param,parameter_eval])
    (Out.argument k (by decide))

/-- Apply already proved decoder rules to nested expressions at a cut.
In particular, identifying a column first identifies its section. -/
def normalize (rs : Rules) : Term → Term
  | .unary op a => substitute rs (.unary op (normalize rs a))
  | .binary op a b => substitute rs (.binary op (normalize rs a) (normalize rs b))
  | .ternary op a b c => substitute rs (.ternary op (normalize rs a) (normalize rs b) (normalize rs c))
  | x => x

theorem normal {ρ : Valuation} (h : Rules.Correct ρ Out.decoder) (x : Term)
    {n : Nat} (hx : normalize Out.decoder x = .var n) : x.eval ρ = ρ n := by
  have eq : (normalize Out.decoder x).eval ρ = x.eval ρ := by
    clear hx
    induction x <;> simp_all only [normalize,h.apply,Term.eval]
  rw [hx] at eq
  exact eq.symm

private theorem params (ℓ : KLaunch) (p : Point) :
    Agree (valuation ℓ 262144 (xyz p)) (Out.env ℓ p 0) := by
  intro n j k h
  simp only [Out.env,param,parameter_eval]

theorem line_eq (hc : Contract ℓ d) (hp : Inside ℓ.grid p)
    (site : w.stream.tile (ℓ:=ℓ) w.home t = p) : w.line t = (strip ℓ p).1 := by
  rw [line,w.eq,shape,site]
  exact (sameRow (params ℓ p) (.var 1) (.var 2) (.var 3) rfl rfl rfl).trans
    (normal (hc.correct hp 0) first (n:=11) (by native_decide))

theorem pair_eq (hc : Contract ℓ d) (hp : Inside ℓ.grid p)
    (site : w.stream.tile (ℓ:=ℓ) w.home t = p) : w.pairIndex t = (strip ℓ p).2 := by
  rw [pairIndex,site,line_eq hc hp site]
  exact (sameColumn (params ℓ p) (.var 1) (.var 2) (.var 3) (.lit (strip ℓ p).1)
    (.var 11) rfl rfl rfl rfl).trans (normal (hc.correct hp 0)
      (column (.var 1) (.var 2) (.var 3) (.var 11)) (n:=13) (by native_decide))

#print axioms line_eq
#print axioms pair_eq

end Proof.Work
end Lachesis.FA4Clc
