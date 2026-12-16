import Proofs.FA4.Output.History
import Proofs.Kit.Value.Tile

/-! # The reads-from edge at the output hand-off

A shared byte fixes a correction lane, vector and word. The publication
and return of the half tile put every other pass outside the interval
from this write to the epilogue warp's read.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Staging

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t s : Thread ℓ} {i g u k z : Nat} {w j r : E} {l : Loc}

/-- The vector address fixes the correction lane, half, vector and
component. To identify the producing tile it suffices to order earlier
and later writes and exclude two stores within the selected tile. -/
theorem vector_rf {F : Thread ℓ → Nat → Nat → Nat → Nat → E → Prop}
    (ha : G.Admitted)
    (facts : ∀ {t i g z k x}, F t i g z k x → t.2.val/128 = 2 ∧ k < 4 ∧
      InRange G x t.1 (oBase g) 32768 ∧
      (G.In x l → ∃ n < 4, l = shared t.1 (vectorBase t.2 g z + k*4 + n)) ∧
      ∃ n v, G.ev x = .own t (t,n) 0 (.acc ⟨word t.1 (vectorBase t.2 g z) k,.write .weak v⟩))
    (h : F t i g z k w) (inside : InRange G r s.1 (oBase g) 32768)
    (ev : ∃ fp v, G.ev r = .unit j ⟨fp,.read .weak (.feed .src) v⟩)
    (hw : G.In w l) (hr : G.In r l)
    (classify : ∀ {x}, G.Writes x → G.In x l → ¬G.IsInit x → ∃ t i g z k, F t i g z k x)
    (before : t.1 = s.1 → w ≠ r → G.Cause w r)
    (earlier : ∀ {i' x}, F t i' g z k x → i' < i → x ≠ w → G.Cause x w)
    (same : ∀ {x}, F t i g z k x → x = w)
    (later : ∀ {i' x}, F t i' g z k x → s.1 = t.1 → i < i' → r ≠ x → G.Cause r x) :
    G.rf w l r := by
  obtain ⟨lane,comp,range,atByte,_,_,hw'⟩ := facts h
  have hc := Fin.ext (range.meet inside hw hr).1
  obtain ⟨_,_,hr'⟩ := ev
  have hne : w ≠ r := by rintro rfl; rw [hw'] at hr'; contradiction
  refine Exec.rf_between ha (by simp [Exec.Reads,Exec.acc?,hr',Lachesis.Op.reads])
    hr (by simp [Exec.IsInit,hr']) (by simp [Exec.IsNc,hr'])
    (by simp [Exec.Writes,Exec.acc?,hw',Lachesis.Op.writes]) hw
    (by simp [Exec.IsInit,hw']) hne (before hc hne) ?_
  intro x wx hx hn ne
  obtain ⟨t',i',g',z',k',h₁⟩ := classify wx hx hn
  obtain ⟨lane',comp',range',atByte',-⟩ := facts h₁
  obtain ⟨hc',n,hlo,hhi,hlo',hhi'⟩ := range.meet range' hw hx
  obtain rfl : g = g' := by unfold oBase at *; omega
  obtain ⟨m,hm,he⟩ := atByte hw
  obtain ⟨m',hm',he'⟩ := atByte' hx
  have hb := he.symm.trans he'
  simp only [shared,Loc.byte.injEq] at hb
  obtain ⟨ht,rfl,rfl⟩ := vectorBase.unique lane lane' comp comp' hm hm' hb.2.2
  obtain rfl : t = t' := Prod.ext (Fin.ext hc') (Fin.ext ht)
  rcases Nat.lt_trichotomy i' i with hi | rfl | hi
  · exact .inl (earlier h₁ hi ne)
  · exact (ne (same h₁)).elim
  · exact .inr (later h₁ hc.symm hi (by
      rintro rfl
      simp [Exec.Writes,Exec.acc?,hr',Lachesis.Op.writes] at wx))

theorem History.drain_rf (H : History d f G) (h : Write f G t i g z k w)
    (h' : Drain f G s i g u j r) (hw : G.In w l) (hr : G.In r l) : G.rf w l r := by
  refine vector_rf (F:=Write f G) (s:=s) H.matrix.admitted
    (fun a => ⟨a.lane,a.component,a.range,a.byte,a.ev⟩) h h'.inside h'.ev hw hr ?_
    (fun hc => h.before_drain H.matrix H.staging h' hc le_rfl)
    (fun a => a.before H.matrix h)
    (fun a => a.unique H.matrix H.staging h)
    (fun a hc => h'.before_write H.matrix H.staging a hc)
  intro x wx hx hn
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
  | write h₁ => exact ⟨_,_,_,_,_,h₁⟩

#print axioms History.drain_rf

end Lachesis.FA4.Out
