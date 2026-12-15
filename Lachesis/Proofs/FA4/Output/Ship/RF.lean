import Proofs.FA4.Output.History
import Proofs.Kit.Value.Tile

/-! # The reads-from edge at the output hand-off

A shared byte fixes a correction lane, vector and word. The publication
and return of the half tile put every other pass outside the interval
from this write to the epilogue warp's read.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t s : Thread ℓ} {i g u k z : Nat} {w j r : E} {l : Loc}

theorem drain_rf (H : History d f G) (h : Write f G t i g z k w)
    (h' : Drain f G s i g u j r) (hw : G.In w l) (hr : G.In r l) : G.rf w l r := by
  have hc := Fin.ext (h.range.meet h'.inside hw hr).1
  have hne : w ≠ r := by rintro rfl; exact h'.read h.access.1
  obtain ⟨_,_,hw'⟩ := h.ev
  obtain ⟨_,_,hr'⟩ := h'.ev
  refine Exec.rf_between H.matrix.admitted (by simp [Exec.Reads,Exec.acc?,hr',Lachesis.Op.reads])
    hr (by simp [Exec.IsInit,hr']) (by simp [Exec.IsNc,hr']) h.access.1 hw
    (by simp [Exec.IsInit,hw']) hne (h.before_drain H.matrix H.staging h' hc le_rfl hne) ?_
  intro x wx hx hn ne
  have use : Touch d f G x := by
    have hh := H.book.uses H.matrix.events hn hx
    obtain ⟨n,hlo,_,rfl⟩ := h.range _ hw
    unfold oBase at hlo
    simp only [shared,Cut.Uses] at hh
    split_ifs at hh <;> first | exact hh | omega
  cases use with
  | consume h₁ => exact (h₁.read wx).elim
  | drain h₁ => exact (h₁.read wx).elim
  | @fill _ b _ _ h₁ =>
    obtain ⟨-,n,-,hhi,hlo,-⟩ := h.range.meet h₁.range hw hx
    have := b.bounds
    have := h.half
    unfold oBase at hhi
    omega
  | @write t' i' g' z' k' h₁ =>
    obtain ⟨hc',n,hlo,hhi,hlo',hhi'⟩ := h.range.meet h₁.range hw hx
    obtain rfl : g = g' := by unfold oBase at *; omega
    obtain ⟨m,hm,he⟩ := h.byte hw
    obtain ⟨m',hm',he'⟩ := h₁.byte hx
    have hb := he.symm.trans he'
    simp only [shared,Loc.byte.injEq] at hb
    obtain ⟨ht,rfl,rfl⟩ := vectorBase.unique h.lane h₁.lane h.component h₁.component hm hm' hb.2.2
    obtain rfl : t = t' := Prod.ext (Fin.ext hc') (Fin.ext ht)
    rcases Nat.lt_trichotomy i' i with hi | hi | hi
    · exact .inl (h₁.before H.matrix h hi ne)
    · subst i'
      exact (ne (h₁.unique H.matrix H.staging h)).elim
    · exact .inr (h'.before_write H.matrix H.staging h₁ hc.symm hi
        (by rintro rfl; exact h'.read wx))

#print axioms drain_rf

end Lachesis.FA4.Out.History
