import Proofs.FA4Clc.Routing.Catalog

/-!
# Introducing a label at a key or the tail

A key's S and P effects occur in its own visit. The corresponding V
and O effects occur in the following visit, which may be the tail.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Front
open FA4 (Thread Profile Point)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {w : Work ℓ} {t : Thread ℓ} {i z pc : Nat} {s : FA4.Site}

theorem keySite (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (occurs : pc ∈ (if z = 0 then peel (t.2.val/32) (f.wins t) else
      repeatKey (t.2.val/32) (f.wins t) (decide (z ≤ w.masks i))))
    (eq : catalog (t.2.val/32) ((w.keyStart i + z)%6) pc =
      some (relative (base i (w.keyStart i + z)) s)) :
    Site w f t ⟨i+1,z,pc⟩ s := by
  refine ⟨home,?_,eq⟩
  cases z with
  | zero => exact (marked_peel hi).mpr occurs
  | succ z =>
    rw [ite_eq_right (Nat.succ_ne_zero _)] at occurs
    exact (marked_key hi (show z < w.extra i from hz)).mpr occurs

theorem followingSite (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (occurs : pc ∈ (if z+1 = 1+w.extra i then tail (t.2.val/32) (f.wins t) (t.2.val%32 == 0)
      else repeatKey (t.2.val/32) (f.wins t) (decide (z+1 ≤ w.masks i))))
    (eq : catalog (t.2.val/32) ((w.keyStart i + z + 1)%6) pc =
      some (relative (base i (w.keyStart i + z + 1)) s)) :
    Site w f t ⟨i+1,z+1,pc⟩ s := by
  refine ⟨home,?_,eq⟩
  rcases hz.lt_or_eq with lt | rfl
  · rw [ite_eq_right (show z+1 ≠ 1+w.extra i by omega)] at occurs
    exact (marked_key hi lt).mpr occurs
  rw [ite_eq_left (Nat.add_comm _ 1)] at occurs
  exact (marked_tail hi).mpr occurs

theorem tailSite (home : t.1 = w.home) (hi : i ≤ w.stream.extra)
    (occurs : pc ∈ tail (t.2.val/32) (f.wins t) (t.2.val%32 == 0))
    (eq : catalog (t.2.val/32) (w.keyStart (i+1)%6) pc =
      some (relative (base i (w.keyStart (i+1))) s)) :
    Site w f t ⟨i+1,1+w.extra i,pc⟩ s := by
  refine ⟨home,?_,?_⟩
  · rw [Nat.add_comm 1,marked_tail hi]
    exact occurs
  simpa only [cursor,Nat.add_sub_cancel,Work.keyStart,Nat.add_assoc] using eq

end Lachesis.FA4Clc.Proof.Routing
