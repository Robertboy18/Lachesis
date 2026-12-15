import Proofs.Kit.Barriers.Visits.Release
import Proofs.FA4Clc.Plan
import Proofs.Kit.Barriers.Trace.Last

/-! # Allocator performer and the exceptions to sparse progress -/

namespace Lachesis.FA4Clc.Proof

open Flow.Barriers Exec.Protocol

def ExpectSkippable (g : Schedule Cut LocalWord Nat) :=
  ∀ {xs p}, g.Path g.start xs → p ∈ xs → p.word = .mb 2336 →
    ∀ n, p.action = .send n (.mb 1 16) → ¬NeedsMeeting xs p

def permissions : Permissions :=
  ⟨12,[false,true].map (fun win => (lane win 0 routes).inp),
    fun w u => wide w || (w == .mb 2336 && u == .mb 1 16)⟩

def permits (d : Front.KDecoded) :=
  permissions.test description d.body 50000 budget.liveness

end Lachesis.FA4Clc.Proof
