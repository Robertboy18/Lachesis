import Proofs.FA4Clc.Write.Decode
import Proofs.FA4.Flow.Rows

/-! # The causal tile supplies the query, head and batch to the forward row calculation. -/

namespace Lachesis.FA4Clc.Proof.Out

open Front Flow Flow.Barriers
open FA4 (seqQ lseAt outputCoords)
open FA4.Cut (lseTerm skipRow oTerms rowTerms)

theorem _root_.Lachesis.FA4Clc.Contract.rowsAt {ℓ : KLaunch} {d : KDecoded} {p : Point} (hc : Contract ℓ d)
    (hp : Inside ℓ.grid p) (x : Nat) {k r : Nat} (hk : k < 2) (hr : r < 128) :
    let ρ := env ℓ p x
    let row := 256 * query ℓ p + (128*k+r)
    (∀ u < 2, ((oTerms k u).map (Term.eval ρ)).map (toInt 32) =
      outputCoords (query ℓ p) (head ℓ p) (batch ℓ p) k u) ∧
    ((skipRow k r).eval ρ = 0 ∨ (skipRow k r).eval ρ = 1) ∧
    ((skipRow k r).eval ρ = 0 → row < seqQ ℓ ∧
      (lseTerm k r).eval ρ = lseAt ℓ row (head ℓ p) (batch ℓ p)) := by
  obtain ⟨hq,hh,hb,hs,bs⟩ := hc.bounds hp
  exact rowTerms (ρ := env ℓ p x) hq hs bs (fun _ _ => Walk.parameter_eval ..) rfl rfl rfl
    (fun _ hn => hc.toForward.lse_bytes hn hh hb) hk hr

end Lachesis.FA4Clc.Proof.Out
