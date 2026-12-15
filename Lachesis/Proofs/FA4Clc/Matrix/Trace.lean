import Proofs.FA4Clc.Paths.Plan
import Proofs.FA4Clc.Matrix.Sites
import Proofs.FA4Clc.Routing.Stages
import Proofs.FA4.Matrix.Cell
import Proofs.FA4.Matrix.Transfer

/-!
# The matrix instructions of one CTA

Multiply and transfer arguments are the scalar operands read by
the decoded instruction. The shape of the unit and its memory
accesses are consequences of the actual step. A rescaling need not
run. If a lane does enter one, it passes the fences of that arm.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow
open FA4 (Point Profile Thread)
open FA4.Matrix (Engine Lane LaneOp Marker)

variable {ℓ : KLaunch} {w : Work ℓ}

namespace Block

variable (b : Block w)

/-- The final PV is in the tail. Earlier PVs are interleaved with
the next QK in the body of the loop. -/
def mul (isO : Bool) (j : Nat) : Point :=
  ⟨b.tile+1,b.z+isO.toNat,
   Paths.mulPC isO (if isO then decide (b.z+1 = 1+w.extra b.tile) else b.z == 0) b.g j⟩

def lane (op : LaneOp) (j : Nat) : Point :=
  match op with
  | .score => b.atKey (b.softPC 1451 2859 4273 + 17*j)
  | .pack => b.atKey (b.softPC 2647 4061 5014 + 9*j + (if j = 3 then 4 else 0))
  | .rescaleLd => b.afterKey (5416 + 230*b.g + 26*j + (if j = 0 then 0 else 1))
  | .rescaleSt => b.afterKey (5416 + 230*b.g + 26*(j+1))
  | .drain => b.afterKey (5878 + 353*b.g + 84*(j/2) + 35*(j%2))

/-- The shared layout is the same for both 16-bit input types.
The instruction descriptor selects bf16 in both operands. -/
def product (isO : Bool) (j : Nat) : Mma :=
  let slot := (2*b.phase + isO.toNat)%3
  Paths.product isO (b.z == 0) b.g slot j

def mulEffect (isO : Bool) (j : Nat) : Effect :=
  ⟨.mma 0 (if isO then some (8*j) else none),
    Paths.operands isO (b.z == 0) b.g ((2*b.phase + isO.toNat)%3) j⟩

def laneEffect (t : Nat) (op : LaneOp) (j : Nat) : Effect :=
  let a : Lane := ⟨op,b.g,j⟩
  ⟨if op.write then .tcSt a.n else .tcLd a.n,[2^16*(32*(t/32%4)) + a.col]⟩

def afterS : Point := b.atKey (b.softPC 1450 2858 4272)
def waitScore : Point := b.atKey (b.softPC 1503 2911 4325)
def waitPack : Point := b.atKey (b.softPC 2666 4080 5033)
def done : Point := b.atKey (b.softPC 2667 4081 5034)
def waitLate : Point := b.atKey (b.softPC 2679 4093 5046)
def doneLate : Point := b.atKey (b.softPC 2680 4094 5047)
def warpP : Point := b.atKey (b.softPC 2681 4095 5048)
def afterP (last : Bool) : Point :=
  b.afterKey ((if b.z+1 = 1+w.extra b.tile then 1231+42*b.g else 986+112*b.g) +
    (if last then 20 else 0))
def afterO : Point := b.tail (5877 + 353*b.g)
def waitDrain : Point := b.tail (6166 + 353*b.g)
def doneDrain : Point := b.tail (6214 + 354*b.g)
def afterRescale : Point := b.afterKey (5415 + 230*b.g)
def waitRescale (store : Bool) : Point := b.afterKey ((if store then 5625 else 5626) + 230*b.g)
def doneRescale : Point := b.afterKey (5627 + 230*b.g)

end Block

namespace Matrix

variable {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}

/-- Fences and waits used on an actual path. -/
inductive Mark (w : Work ℓ) (f : Profile ℓ runs) (t : Thread ℓ) : Point → Marker → Prop where
  | start (b : Block w) (warp : t.2.val/32 = 12) :
      Mark w f t ⟨b.tile+1,0,873⟩ .after
  | query (b : Block w) (warp : t.2.val/32 = 12) :
      Mark w f t ⟨b.tile+1,0,934⟩ .after
  | key (b : Block w) (more : b.z ≠ 0) (warp : t.2.val/32 = 12) :
      Mark w f t ⟨b.tile+1,b.z,1072⟩ .after
  | pv (b : Block w) (last : Bool) (warp : t.2.val/32 = 12) :
      Mark w f t (b.afterP last) .after
  | score (b : Block w) (soft : t.2.val/128 = b.g) :
      Mark w f t b.afterS .after
  | waitScore (b : Block w) (soft : t.2.val/128 = b.g) :
      Mark w f t b.waitScore (.wait false)
  | waitPack (b : Block w) (soft : t.2.val/128 = b.g) :
      Mark w f t b.waitPack (.wait true)
  | done (b : Block w) (soft : t.2.val/128 = b.g) :
      Mark w f t b.done .before
  | waitLate (b : Block w) (soft : t.2.val/128 = b.g) :
      Mark w f t b.waitLate (.wait true)
  | doneLate (b : Block w) (soft : t.2.val/128 = b.g) :
      Mark w f t b.doneLate .before
  | warpP (b : Block w) (soft : t.2.val/128 = b.g) :
      Mark w f t b.warpP .sync
  | drain (b : Block w) {j : Nat}
      (valid : Lane.valid ⟨.drain,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
      (used : f.reached t (b.lane .drain j)) :
      Mark w f t b.afterO .after
  | waitDrain (b : Block w) {j : Nat}
      (valid : Lane.valid ⟨.drain,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
      (used : f.reached t (b.lane .drain j)) :
      Mark w f t b.waitDrain (.wait false)
  | doneDrain (b : Block w) (group : t.2.val/128 = 2) :
      Mark w f t b.doneDrain .before
  | rescale (b : Block w) {op : LaneOp} {j : Nat}
      (valid : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z)
      (arm : op = .rescaleLd ∨ op = .rescaleSt) (used : f.reached t (b.lane op j))
      {p : Point} {m : Marker}
      (endpt : (p,m) ∈ [(b.afterRescale,.after),(b.waitRescale true,.wait true),
        (b.waitRescale false,.wait false),(b.doneRescale,.before)]) :
      Mark w f t p m

structure Trace (w : Work ℓ) (f : Profile ℓ runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) : Prop where
  pc : ∀ {t : Thread ℓ} {n}, t.1 = w.home → n < (runs t).length → (f.pos t n).pc = ((tape t).st n).pc
  grant : ∀ {t : Thread ℓ}, t.1 = w.home → t.2.val = 384 → f.Prior d t ⟨0,0,730⟩
  free : ∀ {t : Thread ℓ} {n}, t.1 = w.home → t.2.val = 384 → n < (runs t).length →
    ((tape t).st n).pc = 1356 → f.pos t n = w.drain 1356
  site : ∀ {t p s}, Site w f t p s → f.Prior d t p ∧ Routing.named d p.pc s
  first : ∀ {t} (b : Block w) (o : Bool), Engine f w.home.val t → f.Prior d t (b.mul o 0)
  pack : ∀ {t : Thread ℓ} (b : Block w) {j}, t.1 = w.home → t.2.val/128 = b.g → j < 4 →
    f.Prior d t (b.lane .pack j)
  mark : ∀ {t : Thread ℓ} {p m}, t.1 = w.home → Mark w f t p m → f.Prior d t p ∧
    ∀ {n}, n < (runs t).length → f.pos t n = p →
      Seen ((ℓ.prog d).env t) ((tape t).st n) (some (m.call.eval (fun _ => 0)))
  issue : ∀ {t : Thread ℓ} {n g z}, t.1 = w.home → n < (runs t).length →
    d.body[((tape t).st n).pc]? = some (g,z) →
    Guard.eval ((ℓ.prog d).env t) ((tape t).st n) g = some true →
    (z matches .mma .. | .tcLd .. | .tcSt ..) →
    ∃ b : Block w, (∃ o j, Engine f w.home.val t ∧ j < 8 ∧ f.pos t n = b.mul o j) ∨
      ∃ op j, Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z ∧ f.pos t n = b.lane op j
  mul : ∀ {t n} (b : Block w) {o j}, Engine f w.home.val t → j < 8 → n < (runs t).length →
    f.pos t n = b.mul o j → Seen ((ℓ.prog d).env t) ((tape t).st n) (some (b.mulEffect o j))
  lane : ∀ {t : Thread ℓ} {n} (b : Block w) {op j}, t.1 = w.home →
    Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) t.2 b.z → n < (runs t).length →
    f.pos t n = b.lane op j → Seen ((ℓ.prog d).env t) ((tape t).st n) (some (b.laneEffect t.2 op j))
  sync : ∀ {t : Thread ℓ} {n}, t.1 = w.home → n < (runs t).length →
    (f.pos t n).pc ∈ [2681,4095,5048] → ∃ b : Block w, t.2.val/128 = b.g ∧ f.pos t n = b.warpP

end Matrix

end Lachesis.FA4Clc.Proof
