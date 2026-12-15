import Proofs.FA4.Flow.Instance

/-!
# A projection of the checked paths

Each projection sees its own predicate on a finite frame and a log. The same log gives presence and values. For a witness at an executed instruction it also gives the surrounding sites, needed when a branch makes an entire group of sites optional.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

abbrev Check := Frame → Log → Bool

def Listed {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
    (d : KDecoded) (f : Profile ℓ runs) (t : Thread ℓ) (s : Slice) (l : Log) : Prop :=
  ∀ z ∈ l, f.Prior d t (s.pos z.1)

structure View (test : Check) {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
    (d : KDecoded) (f : Profile ℓ runs) : Prop where
  visit : ∀ (t : Thread ℓ) (s : Slice), s.Valid (passes ℓ t.1) (keys ℓ) t.2 →
    ∃ l : Log, test (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l ∧ Listed d f t s l
  step : ∀ {t i r}, (runs t)[i]? = some r →
    ∃ (s : Slice) (l : Log) (pc : Nat) (c : Option Call) (base : Nat) (v v' : State),
      s.Valid (passes ℓ t.1) (keys ℓ) t.2 ∧
      test (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l ∧ Listed d f t s l ∧
      (pc,c) ∈ l ∧ f.pos t i = s.pos pc ∧ v.pc = pc ∧ v.fault = false ∧
      Seen ((ℓ.prog d).env t) v (c.map (Call.eval (s.word ℓ base t.1))) ∧
      Valid ((ℓ.prog d).env t) v r v' ∧
      (c.map Call.tag ≠ some .shuffle → c.map Call.tag ≠ some .dealloc → v'.fault = false)

end Lachesis.FA4.Cut
