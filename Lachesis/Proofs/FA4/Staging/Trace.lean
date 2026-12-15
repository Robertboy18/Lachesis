import Proofs.FA4.Matrix.Operands
import Proofs.FA4.LoadBox
import Proofs.FA4.StoreBox
import Proofs.FA4.Profile

/-!
# Shared-memory staging outside the matrix engine

A fill consists of two tensor loads. The query tiles stay in place while keys and values interleave in a ring. The correction lanes lay out the output one swizzled vector at a time, and the epilogue warp drains it in groups of two tensor stores.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Lachesis.FA4.Matrix (qBase kvBase)

inductive Source where
  | q (g : Nat)
  | kv (v : Bool)
  deriving DecidableEq, Repr

namespace Source

def valid (B z : Nat) : Source → Prop
  | .q g => g < 2 ∧ z = 0
  | .kv _ => z < B

def idx : Source → Nat
  | .q _ => 5
  | .kv v => 6 + v.toNat

def base (B i z : Nat) : Source → Nat
  | .q g => qBase g
  | .kv v => kvBase ((2*(i*B+z)+v.toNat)%3)

def full (B i z : Nat) : Source → Nat
  | .q g => 8*g
  | .kv v => Site.ring 32 (2*(i*B+z)+v.toNat)

def empty (B i z : Nat) : Source → Nat
  | .q g => 16+8*g
  | .kv v => Site.ring 56 (2*(i*B+z)+v.toNat)

def phase (B i z : Nat) : Source → Nat
  | .q _ => i
  | .kv v => (2*(i*B+z)+v.toNat)/3

def loadPC (z : Nat) : Source → Nat
  | .q g => 342+33*g
  | .kv false => if z = 0 then 315 else 452
  | .kv true => if z = 0 then 409 else 490

end Source

def oBase (g : Nat) := 3072+32768*g

/-- Each lane writes eight vectors per 16 KiB. The row swizzle uses the lane number's low three bits. -/
def vectorBase (t g j : Nat) :=
  oBase g + 16384*(j/8) + 128*(t%128) + 16*(t%8 ^^^ j%8)

def word (c sh k : Nat) := (List.range 4).map fun n => shared c (sh+k*4+n)

def Vector (c sh : Nat) (r : StepOut Loc) : Prop :=
  r.unit = [] ∧ ∃ es, r.own = [es] ∧ es.length = 4 ∧ ∀ k < 4,
    ∃ v, es[k]? = some (.acc ⟨word c sh k,.write .weak v⟩)

/-- The site of a copy, a lane's vector write, or an instruction marking the publication of a half tile. -/
inductive Op where
  | load (a : Source) (u : Nat)
  | store (g u : Nat)
  | vector (g j : Nat)
  | proxy (drain : Bool) (g : Nat)
  | commit (g : Nat)
  | wait (g : Nat)
  deriving DecidableEq, Repr

namespace Op

def pc (z : Nat) : Op → Nat
  | .load a u => a.loadPC z + 10*u
  | .store g u => 205+8*g+(if u = 0 then 0 else 3-g)
  | .vector g j => 4081+360*g+43*(j/2)+3*(j%2)+(if j < 14 then 0 else 1)
  | .proxy false g => 4387+360*g
  | .proxy true g => 218+4*g
  | .commit g => 209+7*g
  | .wait g => 217+4*g

def point (a : Op) (i z : Nat) : Point := ⟨i+1,z,a.pc z⟩

def valid (B t : Nat) (w : Bool) (z : Nat) : Op → Prop
  | .load a u => t/32 = 14 ∧ w ∧ a.valid B z ∧ u < 2
  | .store g u => t/32 = 13 ∧ w ∧ z = 0 ∧ g < 2 ∧ u < 2
  | .vector g j => t/128 = 2 ∧ z = B ∧ g < 2 ∧ j < 16
  | .proxy false g => t/128 = 2 ∧ z = B ∧ g < 2
  | .proxy true g | .commit g | .wait g => t/32 = 13 ∧ z = 0 ∧ g < 2

def record (ℓ : KLaunch) (d : KDecoded) (c t i z : Nat) (r : StepOut Loc) : Op → Prop
  | .load a u => LoadBox ℓ d c a.idx (a.base (keys ℓ) i z+16384*u) (a.full (keys ℓ) i z) r
  | .store g u => StoreBox ℓ d c (oBase g+16384*u) (work ℓ c i) g u r
  | .vector g j => Vector c (vectorBase t g j) r
  | .proxy .. => r = ⟨[[.fence (.proxy (.sp .shared))]],[]⟩
  | .commit _ => r = ⟨[[.commitGroup true]],[]⟩
  | .wait g => r = ⟨[[.asyncWait (.groupRead (1-g))]],[]⟩

end Op

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}

def Occurs (ℓ : KLaunch) (t : Thread ℓ) (w : Bool) (p : Point) (a : Op) : Prop :=
  0 < p.outer ∧ p.outer ≤ passes ℓ t.1 ∧ a.valid (keys ℓ) t.2 w p.inner ∧ p.pc = a.pc p.inner

def required (ℓ : KLaunch) (t : Thread ℓ) (w : Bool) (p : Point) : Prop :=
  ∃ a, Occurs ℓ t w p a

def Records (ℓ : KLaunch) (d : KDecoded) (t : Thread ℓ) (w : Bool) (p : Point) (r : StepOut Loc) : Prop :=
  ∃ a, Occurs ℓ t w p a ∧ a.record ℓ d t.1 t.2 (p.outer-1) p.inner r

structure Trace (d : KDecoded) (f : Profile ℓ runs) : Prop where
  required : ∀ {t p}, Staging.required ℓ t (f.wins t) p → f.Prior d t p
  record : ∀ {t i r}, (runs t)[i]? = some r →
    Staging.required ℓ t (f.wins t) (f.pos t i) →
    Records ℓ d t (f.wins t) (f.pos t i) r

end Lachesis.FA4.Staging
