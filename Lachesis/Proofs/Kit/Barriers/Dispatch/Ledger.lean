import Proofs.Kit.Barriers.Dispatch.Records
import Proofs.Kit.Barriers.Dispatch.Turns

/-! # The two counters and the response bytes, indexed by issued records -/

namespace Lachesis.Flow.Barriers.Mailbox

open Front Prog Exec.Protocol

/-- One projection of each issued lane. Keep the handles to the
records, since a post and a wait may have the same ordinal. -/
structure Ledger (m : Monitor) (ℓ : KLaunch) (region : String) (base : Nat)
    (issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)) where
  cursor : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Cursor
  act : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Signal
  won : Fin ℓ.nctas × Fin ℓ.nthreads → Bool
  one : ∀ {t u : Fin ℓ.nctas × Fin ℓ.nthreads}, t.1 = u.1 → t.2.val/32 = u.2.val/32 → won t → won u → t = u
  turns : ∀ t, Turns m (t.2.val/32) (won t) (issued t).length (cursor t) (act t)
  record : ∀ {t i r}, (issued t)[i]? = some r → m.Record region base t.1 (cursor t i) r (act t i)
  low : base ≤ m.band.first
  separate : m.full ≠ m.empty ∧ m.full+8 ≤ m.box ∧ m.empty+8 ≤ m.box
  aligned : (m.full-base)%8 = 0 ∧ (m.empty-base)%8 = 0
  width : m.lanes = ℓ.nthreads

namespace Ledger

variable {E : Type} {ℓ : KLaunch} {m : Monitor} {v : String} {base : Nat}
  {issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  (L : Ledger m ℓ v base issued)
  (name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc)
  (j : Fin ℓ.nctas)

def UniqueThrough (M : Nat) :=
  ∀ (t : Fin ℓ.nctas × Fin ℓ.nthreads) i, t.2.val/32 = m.sender → i < (issued t).length → Turns.count (L.act t) i < M →
    (L.cursor t i).late = false

def ack (l : Fin ℓ.nthreads) (n : Nat) (e : E) :=
  ∃ i, i < (issued (j,l)).length ∧ L.act (j,l) i = .ack ∧ Turns.count (L.act (j,l)) i = n+1 ∧
    name e = .own (j,l) i 0 0

def send (n : Nat) (e : E) :=
  ∃ l i, i < (issued (j,l)).length ∧ L.act (j,l) i = .send ∧ Turns.count (L.act (j,l)) i = n ∧
    name e = .unit (j,l) i 0 1

def wait (f : Bool) (n : Nat) (e : E) :=
  ∃ l i, i < (issued (j,l)).length ∧ L.act (j,l) i = .wait f ∧ Turns.count (L.act (j,l)) i + f.toNat = n ∧
    name e = .own (j,l) i 1 0

end Ledger
end Lachesis.Flow.Barriers.Mailbox
