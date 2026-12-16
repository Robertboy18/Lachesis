import Proofs.FA4Clc.Output.History
import Proofs.FA4.Output.Channel

/-! # The statistic channel of a work stream -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t u : Thread ℓ} {b b' : Stats.Cell w}

open Stats (Cell)
open FA4.Out (Channel)

private theorem phase_lt (he : b.extra = b'.extra) (h : b.point true < b'.point true) :
    b.phase < b'.phase := by
  change FA4.Point.Lt _ _ at h
  simp only [FA4.Point.Lt,Cell.point,ite_true] at h
  unfold Cell.phase
  rcases h with earlier | ⟨eq,later|⟨eq',less⟩⟩
  · have hi : b.i < b'.i := by omega
    have := w.earlier_stat hi (z:=b.z+1) (by have := b.key; omega)
    omega
  · rw [Nat.succ.inj eq]; omega
  rw [Nat.succ.inj eq,Nat.succ.inj eq',he] at less
  exact (Nat.lt_irrefl _ less).elim

theorem TileRun.channel (H : TileRun w f tape G) (hw : b.Uses t true) (hr : b.Uses u false) :
    Channel f G t u (b.point true) (b.point false) b.addr := by
  have hc := hw.1.trans hr.1.symm
  apply Channel.of_exchange (b:=b) (H.stats.synchronized H.decode) hw hr hc
    (fun {b'} h hp => phase_lt (b:=b) (b':=b') h hp)
  intro x j hj hx hn lx
  change G.In x (FA4.shared u.1 (b.addr+j)) at lx
  have := b.bounds
  rw [hr.1] at lx
  have got := H.uses (by omega) (.inl (by omega)) hn (.inr hx) lx
  rwa [LocalUse,ite_eq_left (by omega)] at got

#print axioms TileRun.channel
end Lachesis.FA4Clc.Proof
