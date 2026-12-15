import Proofs.FA4Clc.Block
import Proofs.FA4.Protocol.Points

/-!
# Synchronization points used by a half-tile

The first PV operands are released by the softmax lanes. Each warp
releases its final stores through a single elected lane. Correction
contributes the other half of the next release, even on visits that
skip rescaling.
-/

namespace Lachesis.FA4Clc.Proof

open Front
open FA4 (Point Profile Thread)

variable {ℓ : KLaunch} {w : Work ℓ}

namespace Block

variable (b : Block w)

def commitS : Point := b.atKey (if b.z = 0 then 885 + 61*b.g else 1084 + 99*b.g)
def waitS : Point := b.atKey (b.softPC 1449 2857 4271)
def barS : Point := b.atKey (b.softPC 2056 3469 4486)
def barO : Point := b.afterKey (5400 + 230*b.g)
def ready : Point := b.atKey (b.softPC 2669 4083 5036)
def late : Point := b.atKey (b.softPC 2690 4104 5057)

def waitP (last : Bool) : Point :=
  b.afterKey (if b.z+1 = 1+w.extra b.tile then
      if last then 1248 + 42*b.g else 1211 + 49*b.g
    else if last then 1003 + 112*b.g else 966 + 119*b.g)

def commitO : Point := b.tail (1259 + 42*b.g)
def waitO : Point := b.tail (5872 + 352*b.g)
def releaseO : Point :=
  b.afterKey (if b.z+1 = 1+w.extra b.tile then 6215 + 354*b.g else 5629 + 230*b.g)

end Block

namespace Matrix

variable {runs : Thread ℓ → List (StepOut Loc)}

/-- Barrier visits, with the phase counted from the start of this CTA. -/
inductive Site (w : Work ℓ) (f : Profile ℓ runs) (t : Thread ℓ) : Point → FA4.Site → Prop where
  | commitS (b : Block w) (home : t.1 = w.home) (warp : t.2.val/32 = 12) (wins : f.wins t) :
      Site w f t b.commitS (.commit (80+8*b.g) b.phase)
  | waitS (b : Block w) (home : t.1 = w.home) (group : t.2.val/128 = b.g) :
      Site w f t b.waitS (.wait (80+8*b.g) (b.phase+1))
  | barS (b : Block w) (home : t.1 = w.home) (group : t.2.val/128 = b.g) :
      Site w f t b.barS (.bar (3+t.2.val/32) 64 false b.rung (t.2.val%32))
  | barO (b : Block w) (home : t.1 = w.home) (group : t.2.val/128 = 2)
      (hz : b.z+1 < 1+w.extra b.tile) :
      Site w f t b.barO (.bar (3+4*b.g+t.2.val/32%4) 64 true (b.next hz).rung (32+t.2.val%32))
  | ready (b : Block w) (home : t.1 = w.home) (group : t.2.val/128 = b.g) :
      Site w f t b.ready (.arrive (96+8*b.g) b.phase (t.2.val%128))
  | late (b : Block w) (home : t.1 = w.home) (group : t.2.val/128 = b.g) (wins : f.wins t) :
      Site w f t b.late (.arrive (112+8*b.g) b.phase (t.2.val/32%4))
  | waitP (b : Block w) (last : Bool) (home : t.1 = w.home) (warp : t.2.val/32 = 12) :
      Site w f t (b.waitP last) (.wait ((if last then 112 else 96)+8*b.g) (b.phase+1))
  | commitO (b : Block w) (home : t.1 = w.home) (warp : t.2.val/32 = 12) (wins : f.wins t) :
      Site w f t b.commitO (.commit (144+8*b.g) b.tile)
  | waitO (b : Block w) (home : t.1 = w.home) (group : t.2.val/128 = 2) :
      Site w f t b.waitO (.wait (144+8*b.g) (b.tile+1))
  | releaseO (b : Block w) (home : t.1 = w.home) (group : t.2.val/128 = 2) :
      Site w f t b.releaseO (.arrive (96+8*b.g) (b.phase+1) (128+t.2.val%128))
  | engineIn (home : t.1 = w.home) (warp : t.2.val/32 = 12) :
      Site w f t ⟨0,0,732⟩ (.bar 2 416 true 0 t.2.val)
  | softIn (home : t.1 = w.home) (group : t.2.val < 256) :
      Site w f t ⟨0,0,1363⟩ (.bar 2 416 true 0 t.2.val)
  | correctionIn (home : t.1 = w.home) (group : t.2.val/128 = 2) :
      Site w f t ⟨0,0,5266⟩ (.bar 2 416 true 0 t.2.val)
  | engineOut (home : t.1 = w.home) (warp : t.2.val/32 = 12) :
      Site w f t (w.drain 1353) (.bar 2 416 true 1 t.2.val)
  | softOut (home : t.1 = w.home) (group : t.2.val < 256) :
      Site w f t (w.drain 5257) (.bar 2 416 false 1 t.2.val)
  | correctionOut (home : t.1 = w.home) (group : t.2.val/128 = 2) :
      Site w f t (w.drain 6655) (.bar 2 416 false 1 t.2.val)

end Matrix

end Lachesis.FA4Clc.Proof
