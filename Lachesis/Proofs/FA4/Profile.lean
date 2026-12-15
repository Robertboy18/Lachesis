import Proofs.FA4.Point
import Proofs.Kit.Shape

/-!
# A common position for all the effects of a record

The map from run indices to positions needs to reflect order only on the actual run. An obligatory site need not have executed, but it cannot have been skipped on the way to any later position, or on the way to exit.
-/

namespace Lachesis.FA4

open Lachesis.Front

structure Profile (ℓ : KLaunch) (runs : Thread ℓ → List (StepOut Loc)) where
  pos : Thread ℓ → Nat → Point
  wins : Thread ℓ → Bool
  unique : ∀ t : Thread ℓ, ∃! u : Thread ℓ, u.1 = t.1 ∧ u.2.val/32 = t.2.val/32 ∧ wins u
  mono : ∀ {t i j}, j < (runs t).length → i < j → pos t i < pos t j

namespace Profile

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
  (f : Profile ℓ runs) {t : Thread ℓ} {i j : Nat} {p : Point}

/-- `reached` includes a site whether or not it emitted any events. -/
def reached (t : Thread ℓ) (p : Point) : Prop :=
  ∃ i, i < (runs t).length ∧ f.pos t i = p

structure Prior (d : KDecoded) (t : Thread ℓ) (p : Point) : Prop where
  prior : ∀ {i}, i < (runs t).length → p < f.pos t i → ∃ j, j < i ∧ f.pos t j = p
  exit : ∀ {s}, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s →
    Exited ((ℓ.prog d).env t) s → f.reached t p

theorem lt (hi : i < (runs t).length) (hj : j < (runs t).length) :
    f.pos t i < f.pos t j ↔ i < j := by
  refine ⟨fun h => ?_, f.mono hj⟩
  rcases Nat.lt_trichotomy i j with h' | rfl | h'
  · exact h'
  · exact absurd h (Point.irrefl _)
  · exact absurd (Point.trans h (f.mono hi h')) (Point.irrefl _)

theorem inj (hi : i < (runs t).length) (hj : j < (runs t).length) (h : f.pos t i = f.pos t j) :
    i = j := by
  rcases Nat.lt_trichotomy i j with h' | he | h'
  · have := f.mono hj h'
    rw [h] at this
    exact absurd this (Point.irrefl _)
  · exact he
  · have := f.mono hi h'
    rw [h] at this
    exact absurd this (Point.irrefl _)

theorem winner {t' : Thread ℓ} (ha : f.wins t) (hb : f.wins t') (hc : t.1 = t'.1)
    (hw : t.2.val/32 = t'.2.val/32) : t = t' :=
  (f.unique t').unique ⟨hc, hw, ha⟩ ⟨rfl, rfl, hb⟩

end Profile

theorem prior_reached {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {f : Profile ℓ runs} {t : Thread ℓ} {p q : Point}
    (h : f.Prior d t p) (hr : f.reached t q) (hp : p < q) : f.reached t p := by
  obtain ⟨n,hn,rfl⟩ := hr
  obtain ⟨m,hm,he⟩ := h.prior hn hp
  exact ⟨m,lt_trans hm hn,he⟩

end Lachesis.FA4
