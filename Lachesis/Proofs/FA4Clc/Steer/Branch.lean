import Proofs.FA4Clc.Steer.Tests

/-! # The checked guard equalities at every nonterminal key position -/

namespace Lachesis.FA4Clc.Proof.Work
open Flow Flow.Barriers Front

private theorem cons {ρ : Valuation} {x y : Term} {xs : Rules}
    (v : x.eval ρ = y.eval ρ) (tail : Rules.Correct ρ xs) :
    Rules.Correct ρ ((x,y) :: xs) := by
  intro z inZ
  rcases List.mem_cons.mp inZ with rfl|mem
  · exact v
  exact tail z mem

private theorem nil (ρ : Valuation) : Rules.Correct ρ [] := by
  intro z inZ; contradiction

variable {ℓ : KLaunch} (w : Work ℓ) (t i : Nat)

theorem branches (hi : i ≤ w.extra t) :
    Rules.Correct (w.view t i) (tests (w.part t i) (w.following t i)) := by
  let b := w.following t i
  let ρ := w.view t i
  let plain := if b == .masked then [] else [(lower (.var 16) (.lit 1),bit b.tail)]
  have endAt := w.total t
  have tail : b.tail = decide (w.extra t ≤ i) := w.isTail t i
  have again : b.iter = decide (i < w.extra t) := w.iter t i
  have masked : (b == .masked) = decide (i < w.masks t) := w.masked t i
  have toPlain (le : i ≤ w.masks t) : Rules.Correct ρ plain := by
    dsimp only [plain]
    split
    · exact nil _
    rename_i stop
    simp only [masked,decide_eq_true_eq] at stop
    refine cons (less (w.p t) 1 (by decide) b.tail ?_) (nil _)
    rw [tail,decide_eq_true_eq,extra,rest]
    omega
  let middle : Rules := [(diff (inc (.var 20)) (.var 14),bit b.iter),
    (diff (.var 20) minus2,bit b.iter),(diff (inc (.var 22)) (.lit 4294967295),bit b.iter)]
  have inner (h : 0 < i) {zs : Rules} (ok : Rules.Correct ρ zs) : Rules.Correct ρ (middle ++ zs) := by
    obtain ⟨x,y,z⟩ := three (n := w.nominal t) (i := i-1) (by omega) b.iter (by
      rw [again,decide_eq_true_eq]; omega)
    rw [w.before t] at x
    exact cons x (cons y (cons z ok))
  unfold part
  split
  · rename_i peel
    refine cons (less (w.nominal t) 2 (by decide) b.tail ?_) (cons
      (less (w.m t) 1 (by decide) (b != .masked) ?_) (toPlain (by omega)))
    · rw [tail,decide_eq_true_eq]
      omega
    · change _ ↔ (!(b == .masked)) = true
      simp [masked]
      unfold masks
      omega
  rename_i pos
  split
  · rename_i early
    refine cons (inc_test (u := w.m t) (i := i-1) (show i-1 < w.masks t by omega)
      (b == .masked) ?_) (inner (by omega) (toPlain early))
    rw [masked,decide_eq_true_eq]
    change _ < w.masks t ↔ _
    omega
  rename_i late
  change i ≤ w.masks t + w.rest t at hi
  refine cons (inc_test (u := w.p t) (i := i-1-w.masks t) (show i-1-w.masks t < w.rest t by omega)
    b.iter ?_) (inner (by omega) (nil _))
  rw [again,decide_eq_true_eq,extra]
  change _ < w.rest t ↔ _
  omega

#print axioms branches
end Lachesis.FA4Clc.Proof.Work
