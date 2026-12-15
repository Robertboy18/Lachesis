import Proofs.FA4.Warp.Register
import Proofs.Kit.Warp.Protect

/-! # Safety of the warpgroup's register round -/

namespace Lachesis.FA4.Meetings

open Lachesis.Front

theorem Scope.protect {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (scope : Scope f G) (view : Cut.View inspect d f) (he : (ℓ.prog d).Executes runs G) (ha : G.Admitted)
    (hb : ℓ.nthreads = 512) (hn : ∀ t, ((ℓ.prog d).env t).NoCancel) (c g : Nat) :
    G.Protected (.wg c g) ((ℓ.prog d).Complete runs) :=
  .resource (by rw [he.space]; rfl)
    (fun _ hi hl => (scope hi hl).modifies.2)
    (fun _ _ hi hj hl hl' => (scope hi hl).atomic (scope hj hl') hl hl')
    (scope.defined view he ha)
    (fun hc _ _ hi hl => scope.owed view he ha hi hl hb hc hn)

end Lachesis.FA4.Meetings
