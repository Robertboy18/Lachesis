import Proofs.Kit.Warp.Election
import Proofs.Kit.Flow.Tape

/-! # A later election can nominate the recorded lane

The chosen id is taken from the meeting's offers, which need not agree.
Use the range on the result of the supplying election, not the bound on
the argument the current lane offered.
-/

namespace Lachesis.Warp.Elections

open Lachesis.Front Lachesis.Flow

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {v : State}

theorem eligible (h : Elections ℓ d runs wins)
    (hr : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) v) (hf : v.fault = false) :
    ∃ n < 32, v.elected = none ∨ v.elected = some n := by
  obtain ⟨x,rfl⟩ := of_run hr
  have go (i : Nat) (hi : i ≤ (runs t).length) (hf : (x.st i).fault = false) :
      ∃ n < 32, (x.st i).elected = none ∨ (x.st i).elected = some n := by
    induction i with
    | zero =>
      rw [x.start]
      exact ⟨0,by decide,.inl rfl⟩
    | succ i ih =>
      have hv := List.getElem?_eq_getElem (show i < (runs t).length from hi)
      have hs := x.step hv
      obtain ⟨hprev,g,z,hz,hf'⟩ := stepFacts hs
      by_cases he : g.eval ((ℓ.prog d).env t) (x.st i) ≠ some true ∨ isElect z = false
      · rw [hf'.elected hf he]
        exact ih (Nat.le_of_succ_le hi) hprev
      push Not at he
      have hq := took hz he.1 hprev hs
      obtain ⟨dst,pred,mask,rfl⟩ : ∃ dst pred mask, z = .elect dst pred mask := by
        cases z <;> simp [isElect] at he ⊢
      obtain ⟨c,hc⟩ := hq
      obtain ⟨n,hn,he,_⟩ := h hv hz hc hf
      exact ⟨n,hn,.inr he⟩
  exact go _ le_rfl hf

end Lachesis.Warp.Elections
