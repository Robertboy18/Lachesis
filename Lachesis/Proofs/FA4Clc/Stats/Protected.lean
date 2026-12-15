import Proofs.FA4Clc.Stats.Order
import Proofs.Kit.ByLocation

/-! # Protection of a byte of either row statistic -/

namespace Lachesis.FA4Clc.Proof.Stats

open Front Flow
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {l : Loc}

theorem Execution.protected (H : Execution w f tape G) (hd : decodeKernelText text = .ok d)
    (coherent : ∀ e, ¬G.IsNc e)
    (classify : ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → Touch w f G e) :
    G.Protected l ((ℓ.prog d).Complete runs) := by
  refine Exec.Protected.of_data H.input.matrix.admitted coherent classify ?_ Touch.data
    (Touch.origin H) Touch.writes_num
    (fun h h' hl hl' hw hne _ => h.order H hd h' hl hl' hw hne) (Touch.cover H hd)
  rintro x e h hl ⟨k,v,he⟩ hw
  obtain ⟨_,_,_,rfl⟩ := h.range hl
  simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hw
  subst k
  rw [Exec.wv,he,H.input.matrix.events.initial_value he]
  rfl

end Lachesis.FA4Clc.Proof.Stats
