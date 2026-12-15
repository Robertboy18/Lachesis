import Proofs.FA4.Stats.Order
import Proofs.Kit.ByLocation

/-! # Every access to a shared statistic -/

namespace Lachesis.FA4

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {l : Loc}

theorem Stats.protected (H : Matrix.Execution d f G) (T : Stats.Trace d f)
    (coherent : ∀ e, ¬G.IsNc e)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → Stats.Touch f G e) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  refine Exec.Protected.of_data H.admitted coherent classify ?_ Stats.Touch.data
    (Stats.Touch.origin H) Stats.Touch.writes_num
    (fun h h' hl hl' hw hne _ => h.order H T h' hl hl' hw hne) (Stats.Touch.cover H T)
  rintro w e h hl ⟨k,v,he⟩ hw
  obtain ⟨_,_,_,_,rfl⟩ := h.range hl
  simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hw
  subst k
  rw [Exec.wv,he,H.events.initial_value he]
  rfl

end Lachesis.FA4
