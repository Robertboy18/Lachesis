import Proofs.FA4.Stats.Order
import Proofs.Kit.ByLocation

/-! # Every access to a shared statistic -/

namespace Lachesis.FA4

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {l : Loc}

theorem Stats.Exchange.Synchronized.protected {B : Type} {D : Stats.Exchange ℓ B}
    (H : D.Synchronized d f G)
    (coherent : ∀ e, ¬G.IsNc e)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → D.Touch f G e) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  refine Exec.Protected.of_data H.admitted coherent classify ?_ Stats.Exchange.Touch.data
    (Stats.Exchange.Touch.origin H.events) Stats.Exchange.Touch.writes_num
    (fun h h' hl hl' hw hne _ => H.order h h' hl hl' hw hne) H.cover
  rintro w e h hl ⟨k,v,he⟩ hw
  obtain ⟨t,b,_,hit⟩ := h
  obtain ⟨_,_,rfl⟩ := hit.byte.mp hl
  simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hw
  subst k
  rw [Exec.wv,he,H.events.initial_value he]
  rfl

end Lachesis.FA4
