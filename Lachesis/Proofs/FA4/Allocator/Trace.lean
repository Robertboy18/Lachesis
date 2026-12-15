import Proofs.FA4.Warp.Room
import Proofs.FA4.Matrix.Touch

/-! # FA4's allocator protocol

Warp 12 requests the CTA's full Tensor Memory. All lanes load the
published base. The trace keeps that load's value symbolic up to
deallocation, including a possible failed meeting there.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front
open Protocol (At)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
  {E : Type} {d : KDecoded} {f : Profile ℓ runs}

def drain (ℓ : KLaunch) (c pc : Nat) : Point := ⟨passes ℓ c + 1,0,pc⟩

def readSlot (c : Nat) (v : Val) : StepOut Loc := ⟨[[.acc ⟨slot c,.read .weak .ret v⟩]],[]⟩

/-- An address obtained by reading the grant slot. This depends only on
the records, so all state sequences for the same run can use it. -/
def Base (runs : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) (x : Nat) : Prop :=
  ∃ v, ∃ j : Nat, (runs t)[j]? = some (readSlot t.1 v) ∧ Loaded 4 v x

def Release (d : KDecoded) (runs : Thread ℓ → List (StepOut Loc)) (t : Thread ℓ) (r : StepOut Loc) : Prop :=
  ∃ x, Base runs t x ∧
    ((∃ s, Free (ℓ.env d t.1 t.2) s t.1 x r) ∨
     ((∃ m ins, r = ⟨[[.meet (.meet t.1 (t.2.val/32) m) ⟨1110,Nat.pair 512 x⟩ ins]],[]⟩) ∧
      ∀ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s → ¬Exited ((ℓ.prog d).env t) s))

structure Trace (d : KDecoded) (f : Profile ℓ runs) : Prop where
  grants : Grants d f
  prior : ∀ {t : Thread ℓ}, t.2.val / 32 = 12 →
    f.Prior d t ⟨0,0,556⟩ ∧ f.Prior d t (drain ℓ t.1 1106) ∧ f.Prior d t (drain ℓ t.1 1110)
  load : ∀ {t i r}, (runs t)[i]? = some r → (f.pos t i).pc = 559 →
    t.2.val / 32 = 12 ∧ f.pos t i = ⟨0,0,559⟩ ∧ ∃ v, r = readSlot t.1 v
  give : ∀ {t i r}, (runs t)[i]? = some r → (f.pos t i).pc = 1106 →
    t.2.val / 32 = 12 ∧ f.pos t i = drain ℓ t.1 1106 ∧ ∃ s, GiveUp (ℓ.env d t.1 t.2) s t.1 r
  free : ∀ {t i r}, (runs t)[i]? = some r → (f.pos t i).pc = 1110 →
    t.2.val / 32 = 12 ∧ f.pos t i = drain ℓ t.1 1110 ∧ Release d runs t r

def FromAllocator (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (a : E) : Prop :=
  ∃ t p k, At f G t p k a ∧ (p.pc = 556 ∨ p.pc = 559 ∨ p.pc = 1106 ∨ p.pc = 1110)

structure Scope (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  word : ∀ {a c}, ¬G.IsInit a → G.In a (.alloc c) → FromAllocator f G a
  base : ∀ {a c l}, ¬G.IsInit a → G.In a l → l ∈ slot c → FromAllocator f G a
  cell : ∀ {a c r j}, ¬G.IsInit a → G.In a (.cell c r j) →
    FromAllocator f G a ∨ ∃ t p i, Matrix.Touch f G t p i a

end Lachesis.FA4.Allocator
