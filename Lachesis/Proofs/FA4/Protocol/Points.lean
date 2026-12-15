import Proofs.FA4.Protocol.Trace
import Proofs.Kit.Protocol.Prefix

/-! # Recovering an earlier labelled site -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p p' : Point} {s : Site} {b m i j k : Nat} {a q : E}

theorem Label.role (hl : Label f t p s) :
    FA4.role ℓ t.1.val t.2.val (f.wins t) p = some s.act := by
  unfold Label at hl
  simp [FA4.role,roleAt,hl]

theorem Label.unique {s' : Site} (hl : Label f t p s) (hl' : Label f t p s') : s = s' :=
  Option.some.inj (hl.symm.trans hl')

theorem Trace.record (h : Trace d f) (he : f.reached t p) (hl : Label f t p s) :
    ∃ i r, (runs t)[i]? = some r ∧ f.pos t i = p ∧ Records t.1.val (some s.act) r := by
  obtain ⟨i,hi,rfl⟩ := he
  have hr := List.getElem?_eq_getElem hi
  exact ⟨i,_,hr,rfl,hl.role ▸ h.records hr⟩

theorem At.reached (h : At f G t p k a) : f.reached t p := by
  obtain ⟨i,_,hi,hp,_⟩ := h
  exact ⟨i,hi,hp⟩

theorem At.po (ha : At f G t p k a) (hx : (ℓ.prog d).ExecutesUpTo runs G)
    (hq : At f G t p' j q) (hlt : p < p') : G.po a q := by
  obtain ⟨i,_,hi,rfl,he⟩ := ha
  obtain ⟨i',_,hi',rfl,he'⟩ := hq
  exact hx.order he he' (.inl ((f.lt hi hi').mp hlt))

theorem WaitAt.reached (h : WaitAt f G t p s q) : f.reached t p := At.reached h

theorem SendAt.reached (h : SendAt f G t p s a) : f.reached t p := by
  cases s <;> first | exact At.reached h | exact At.reached h.choose_spec.1

end Lachesis.FA4.Protocol
