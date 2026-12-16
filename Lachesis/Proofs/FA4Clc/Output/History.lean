import Proofs.FA4Clc.Payload
import Proofs.FA4Clc.Output.Coordinates
import Proofs.FA4Clc.Output.Column
import Proofs.FA4Clc.Output.Tensor
import Proofs.FA4Clc.Paths.Visits
import Proofs.FA4.Output.Supply

/-!
# Reading a tile of the winning stream

One profile orders all the roles. Only threads of the CTA that
actually took this tile are required to reach the end of their tapes.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)
open Lachesis.Float (bf16)
open FA4.Out (Values)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {p : FA4.Point} {u i h b n : Nat}

structure AtRow (w : Work ℓ) (u i h b : Nat) : Prop where
  tile : u ≤ w.stream.extra
  inside : Inside ℓ.grid (w.stream.tile (ℓ:=ℓ) w.home u)
  row : i/256 = Out.query ℓ (w.stream.tile (ℓ:=ℓ) w.home u)
  head : Out.head ℓ (w.stream.tile (ℓ:=ℓ) w.home u) = h
  batch : Out.batch ℓ (w.stream.tile (ℓ:=ℓ) w.home u) = b
  query : i < FA4.seqQ ℓ

structure TileRun (w : Work ℓ) (f : Profile ℓ runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) : Prop where
  decode : decodeKernelText text = .ok d
  contract : Contract ℓ d
  shape : TileShape ℓ d
  values : Values bf16 ℓ d
  run : (ℓ.prog d).Runs runs
  sound : ¬G.Wrong
  stats : Stats.Execution w f tape G
  output : Output.Context w f tape G
  enclosed : ∀ r k, Matrix.Enclosed G w.home r k
  checked : ∃ g, Checked d g
  active : ∀ t : Thread ℓ, t.1 = w.home → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)
  path : ∃ win v, w = Work.ofStream (ℓ:=ℓ) w.home (v w.home) ∧
    Paths.ProfileOf tape win v f ∧ Out.Trace G tape win v
  stable : FA4.Out.Stable d G
  uses : ∀ {n x}, 284 ≤ n → (n < 2332 ∨ 3072 ≤ n) → ¬G.IsInit x → G.IsMemOp x →
    G.In x (FA4.shared w.home n) → LocalUse d G f w n x
  unique : ∀ {x y k a}, ¬G.IsInit x → G.Writes x → G.In x (.heap k a) →
    ¬G.IsInit y → G.Writes y → G.In y (.heap k a) → x = y

namespace TileRun
variable (H : TileRun w f tape G)
include H

theorem valid : ¬G.Invalid := fun h => H.sound (.inr (.inr (.inr (.inl h))))

theorem matrix : Matrix.Execution w f tape G := H.stats.input.matrix

theorem facts : (Matrix.timeline w f G).Facts w.home d f G :=
  H.matrix.facts H.enclosed

theorem reached (ht : t.1 = w.home) (hp : f.Prior d t p) : f.reached t p :=
  hp.exit (tape t).last_run (H.active t ht)

theorem listed (ht : t.1 = w.home) (hp : Paths.listed w t.2 (f.wins t) p) :
    f.reached t p := by
  obtain ⟨_,_,eq,A,_⟩ := H.path
  exact H.reached ht (A.earlier eq ht hp)

theorem pc (hit : n < (runs t).length) (hp : f.pos t n = p) :
    ((tape t).st n).pc = p.pc := by
  obtain ⟨_,_,_,A,_⟩ := H.path
  exact (A.pc hit).symm.trans (congrArg FA4.Point.pc hp)

theorem details {guard op} (ht : t.1 = w.home) (hit : n < (runs t).length)
    (hp : f.pos t n = p) (mem : Paths.listed w t.2 (f.wins t) p)
    (line : d.body[p.pc]? = some (guard,op)) (yes : (Paths.values w t.2 (f.wins t) p).isSome) :
    (Paths.registers p.pc).mapM (((tape t).st n).val ((ℓ.prog d).env t)) =
      some (Paths.readings w t.2 p) := by
  obtain ⟨_,_,eq,A,_⟩ := H.path
  exact A.details eq ht hit hp mem line yes

theorem visits_eq (R : AtRow w u i h b) : 1 + w.extra u = visits ℓ i :=
  Work.visits_eq H.contract R.inside rfl R.row

end TileRun
end Lachesis.FA4Clc.Proof
