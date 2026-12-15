import Proofs.FA4Clc.Stats.Access

/-!
# The two barriers of each row exchange

The producer sends after its store. The matching correction
warp receives before the load and returns the slot as soon as
both loads of its half have issued. The producer has waited
for that return before writing the slot again.
-/

namespace Lachesis.FA4Clc.Proof.Stats.Cell.Uses

open Front
open FA4 (Thread Point Profile)
open Routing (Site)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ}
  {w : Work ℓ} {b : Cell w} (f : Profile ℓ runs)

@[local simp] private theorem by_pc {o j p q : Nat} :
    (⟨o,j,p⟩ : Point) < ⟨o,j,q⟩ ↔ p < q := by
  change Point.Lt _ _ ↔ _
  simp [Point.Lt]

theorem send (h : b.Uses t true) :
    ∃ p, b.point true < p ∧ Site w f t p (.bar (3+b.row/32) 64 false b.phase (b.row%32)) := by
  have ht : t.2.val = b.row := h.2
  have hs := (Routing.statistic_write (f := f) h.1 b.tile b.key (by rw [ht]; exact b.bound)).1
  rw [ht] at hs
  refine ⟨_,?_,hs⟩
  cases he : b.extra <;> by_cases ht : b.z+1 = 1+w.extra b.i <;>
    by_cases hm : b.z+1 ≤ w.masks b.i <;> simp [point,he,ht,hm] <;> omega

theorem reuse (h : b.Uses t true) :
    ∃ p, p < b.point true ∧ Site w f t p (.wait (192+8*(b.row/128)) b.phase) := by
  have ht : t.2.val = b.row := h.2
  have hs := (Routing.statistic_write (f := f) h.1 b.tile b.key (by rw [ht]; exact b.bound)).2
  rw [ht] at hs
  refine ⟨_,?_,hs⟩
  exact .inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩

theorem receive (h : b.Uses t false) :
    ∃ p, p < b.point false ∧ Site w f t p (.bar (3+b.row/32) 64 true b.phase (32+t.2.val%32)) := by
  have ht : t.2.val = 256+b.row%128 := h.2
  have hb := b.bound
  have hs := (Routing.statistic_read (f := f) (g := b.row/128) h.1 b.tile b.key
    (by omega) (by omega)).1
  have eq : 3+4*(b.row/128)+t.2.val/32%4 = 3+b.row/32 := by omega
  rw [eq] at hs
  refine ⟨_,?_,hs⟩
  by_cases tail : b.z+1 = 1+w.extra b.i <;> simp [point,tail] <;> omega

theorem retire (h : b.Uses t false) :
    ∃ p, b.point false < p ∧ Site w f t p (.arrive (192+8*(b.row/128)) b.phase (t.2.val%128)) := by
  have ht : t.2.val = 256+b.row%128 := h.2
  have hb := b.bound
  have hs := (Routing.statistic_read (f := f) (g := b.row/128) h.1 b.tile b.key
    (by omega) (by omega)).2
  refine ⟨_,?_,hs⟩
  cases he : b.extra <;> by_cases tail : b.z+1 = 1+w.extra b.i <;>
    simp [point,he,tail] <;> omega

end Lachesis.FA4Clc.Proof.Stats.Cell.Uses
