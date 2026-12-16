import Proofs.FA4Clc.Output.Decode
import Proofs.FA4Clc.Output.Cap
import Proofs.FA4Clc.Output.Bounds

/-!
# Per-tile key count

Steering and the global write calculation use the same reversed query
block. The PTX takes the signed minimum of two rounded-up endpoints.
The remaining unmasked iterations are capped by the lower diagonal of
the tile, shifted down by seven bits.
-/

namespace Lachesis.FA4Clc

open Front Flow Flow.Barriers Flow.Barriers.Walk
open FA4 (arg seqQ)
open FA4.Out (seqK)

variable {ℓ : KLaunch} {d : KDecoded} {i : Nat}

namespace Proof.Work

open Lachesis.FA4Clc.Proof.Out (Point query strip)

variable {w : Work ℓ} {t : Nat} {p : Point}

set_option maxRecDepth 192 in
theorem end_eq (hc : Contract ℓ d) (hp : Inside ℓ.grid p)
    (site : w.stream.tile (ℓ:=ℓ) w.home t = p) :
    w.endPos t = ofInt 32 (diagonal ℓ (query ℓ p)) := by
  rw [← (w.computed t).1,line_eq hc hp site]
  exact end_word (valuation ℓ 262144 (fun _ => 0)) (seqQ ℓ) (seqK ℓ) (blocks ℓ) (strip ℓ p).1 (param_at _ _) (param_at _ _) (param_at _ _) (hc.range hp).1 hc.rows

set_option maxRecDepth 192 in
theorem nominal_eq (hc : Contract ℓ d) (hp : Inside ℓ.grid p)
    (site : w.stream.tile (ℓ:=ℓ) w.home t = p) :
    toInt 32 (w.nominal t) = keyBlocks ℓ (query ℓ p) := by
  rw [← (w.computed t).2.1,end_eq hc hp site]
  exact nominal_word (valuation ℓ 262144 (fun _ => 0)) (seqK ℓ) (ofInt 32 (diagonal ℓ (query ℓ p))) (param_at _ _)
    (Nat.mod_lt _ (by decide : 0 < 256^4)) (by unfold ofInt; omega)

theorem visits_eq (hc : Contract ℓ d) (hp : Inside ℓ.grid p)
    (site : w.stream.tile (ℓ:=ℓ) w.home t = p) (row : i/256 = query ℓ p) :
    1 + w.extra t = visits ℓ i := by
  rw [(w.total t).1,nominal_eq hc hp site,visits,row]

/-- Every block after the two masked portions is entirely within the
row's active prefix. The tile's lower diagonal bounds the plain count. -/
theorem plain_block (hc : Contract ℓ d) (hs : TileShape ℓ d) (hp : Inside ℓ.grid p)
    (site : w.stream.tile (ℓ:=ℓ) w.home t = p)
    (hi : i < seqQ ℓ) (row : i/256 = query ℓ p)
    {z : Nat} (plain : w.masks t < z) (hz : z < 1+w.extra t) :
    128*(visits ℓ i - 1 - z)+128 ≤ kept ℓ i := by
  have hq : 256 * query ℓ p < seqQ ℓ := by omega
  have hcap : toInt 32 (w.cap t) = max ((diagonal ℓ (query ℓ p)-256)/128) 0 := by
    rw [← (w.computed t).2.2.1,end_eq hc hp site]
    exact cap_value _ (hs.endpoint hq) _
  have hrest : w.rest t ≤ (toInt 32 (w.cap t)).toNat := by
    rw [rest,← (w.computed t).2.2.2.2.2,signed_min]; omega
  rw [hcap,← row] at hrest
  have hv := visits_eq hc hp site row
  have hcnt := hs.visit_bounds hi
  unfold extra at hv hz
  unfold diagonal at hrest
  unfold kept
  omega

#print axioms nominal_eq
#print axioms visits_eq
#print axioms plain_block

end Proof.Work
end Lachesis.FA4Clc
