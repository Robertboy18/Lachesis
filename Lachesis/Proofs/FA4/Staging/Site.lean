import Proofs.FA4.Staging.Vector
import Proofs.FA4.Staging.Positions
import Proofs.FA4.Matrix.Links

/-! # Reading individual staging sites out of the common run -/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (At Label)
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p q : Point} {a a' : Op} {w : Bool} {i z : Nat} {r : StepOut Loc}

theorem Occurs.unique (h : Occurs ℓ t w p a) (h' : Occurs ℓ t w p a') : a = a' := by
  obtain ⟨-,-,hv,hp⟩ := h
  obtain ⟨-,-,hv',hp'⟩ := h'
  have he := Op.ofPC_pc hv
  rw [← hp,hp',Op.ofPC_pc hv'] at he
  exact (Option.some.inj he).symm

theorem occurs (hi : i < passes ℓ t.1) (ha : a.valid (keys ℓ) t.2 w z) :
    Occurs ℓ t w (a.point i z) a := ⟨Nat.succ_pos i,hi,ha,rfl⟩

theorem Trace.before (T : Trace d f) (h : Occurs ℓ t (f.wins t) p a)
    (hr : f.reached t q) (hp : p < q) : f.reached t p :=
  prior_reached (T.required ⟨a,h⟩) hr hp

theorem Trace.at_point (T : Trace d f) (h : Occurs ℓ t (f.wins t) p a)
    (hr : f.reached t p) :
    ∃ n r, (runs t)[n]? = some r ∧ f.pos t n = p ∧ a.record ℓ d t.1 t.2 (p.outer-1) p.inner r := by
  obtain ⟨n,hn,rfl⟩ := hr
  have he := List.getElem?_eq_getElem hn
  obtain ⟨b,hb,hrec⟩ := T.record he ⟨a,h⟩
  exact ⟨_,_,he,rfl,h.unique hb ▸ hrec⟩

theorem Trace.mark (T : Trace d f) (H : Execution d f G) {x : Ev Loc}
    (h : Occurs ℓ t (f.wins t) p a) (hr : f.reached t p)
    (hm : ∀ r, a.record ℓ d t.1 t.2 (p.outer-1) p.inner r → r = ⟨[[x]],[]⟩) :
    ∃ e n, At f G t p 0 e ∧ G.ev e = .own t (t,n) 0 x := by
  obtain ⟨n,r,he,hp,hrec⟩ := T.at_point h hr
  obtain rfl := hm _ hrec
  obtain ⟨e,hev⟩ := H.events.own_of (k := 0) (j := 0) (x := x) he rfl
  exact ⟨e,n,⟨_,_,(List.getElem?_eq_some_iff.mp he).1,hp,hev⟩,hev⟩

end Lachesis.FA4.Staging
