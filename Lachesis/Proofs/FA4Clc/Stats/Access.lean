import Proofs.FA4Clc.Input.Access
import Proofs.FA4Clc.Routing.Statistics
import Proofs.FA4Clc.Paths.Plan
import Proofs.FA4.Stats.Trace

/-!
# A statistic sent to the correction lanes

The first key sets the scale. Each later key sends a statistic, and
the tail sends two. Index the exchange by the key just finished so
that the return wait before the store is in that key's visit.
-/

namespace Lachesis.FA4Clc.Proof.Stats

open Front Flow
open FA4 (Thread Point Profile)
open FA4.Stats (Request)

variable {ℓ : KLaunch} {w : Work ℓ}

structure Cell (w : Work ℓ) where
  i : Nat
  z : Nat
  row : Nat
  extra : Bool
  tile : i ≤ w.stream.extra
  key : z ≤ w.extra i
  tail : extra → z = w.extra i
  bound : row < 256

namespace Cell

variable (c : Cell w)

def request (write : Bool) : Request := ⟨write,c.row,c.extra⟩

def addr := (c.request true).addr

def phase := w.keyStart c.i + (c.z+1) + c.i

def point (write : Bool) : Point :=
  let tail := c.z+1 = 1+w.extra c.i
  let pc := if write then
      if tail then 5209+c.extra.toNat else if c.z+1 ≤ w.masks c.i then 3468 else 4485
    else if tail then 5865+353*(c.row/128)+c.extra.toNat else 5401+230*(c.row/128)
  ⟨c.i+1,c.z+1,pc⟩

def Uses (t : Thread ℓ) (write : Bool) : Prop :=
  t.1 = w.home ∧ t.2.val = (c.request write).lane

theorem bounds : c.addr % 4 = 0 ∧ 284 ≤ c.addr ∧ c.addr+4 ≤ 2332 := by
  have hb := c.bound
  unfold addr request Request.addr
  cases c.extra <;> simp <;> omega

end Cell

def sites := [3468,4485,5209,5210,5401,5631,5865,5866,6218,6219]

variable {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}

/-- Only the scalar instruction and its address are needed in addition
to the synchronization profile and the tiling of each stream. -/
structure Execution (w : Work ℓ) (f : Profile ℓ runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  input : Input.Execution w f tape G
  prior : ∀ {t : Thread ℓ} {c : Cell w} {wr}, c.Uses t wr → f.Prior d t (c.point wr)
  place : ∀ {t : Thread ℓ} {n}, t.1 = w.home → n < (runs t).length →
    (f.pos t n).pc ∈ sites → ∃ c : Cell w, ∃ wr, c.Uses t wr ∧ f.pos t n = c.point wr
  address : ∀ {t : Thread ℓ} {n mask i} {c : Cell w} {wr}, n < (runs t).length →
    c.Uses t wr → f.pos t n = c.point wr → d.body[((tape t).st n).pc]? = some (mask,i) →
    (Paths.args i).mapM (((tape t).st n).val ((ℓ.prog d).env t)) = some [1024+(c.request wr).addr]

end Lachesis.FA4Clc.Proof.Stats
