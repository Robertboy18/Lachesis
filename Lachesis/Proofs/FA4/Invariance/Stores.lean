import Proofs.FA4.Invariance.Sites

/-!
# The reciprocal and logarithm in the stored words

Use the same two dependency graphs as the accuracy proof. Recompute
their origin tables cutting at approximation sites. In each graph,
check the store against the expression with its approximation replaced
by a snapshot of the corresponding destination.
-/

namespace Lachesis.FA4.Out.Exact

open Lachesis.Front Lachesis.Flow
open Origin (result tables)

def table (cs : List Flow.Line) := tables (pin cs (fun _ => false)) cs

namespace Drain
open Normalize

def index (d : KDecoded) (g : Nat) :=
  let cs := code d g
  site cs (table cs) .rcp (argument (result cs 0))

def check (d : KDecoded) (g : Nat) : Bool :=
  let cs := code d g
  let s := result cs 0
  let t := table cs
  let j := index d g
  producer cs t .rcp (argument s) j &&
    (List.range 64).all fun q => Origin.stored cs t (write g (q/4)) (q%4) 4
      (source g q (result cs j) id)

end Drain

namespace Statistic
open Log

def index (d : KDecoded) (g : Nat) :=
  let cs := code d g
  site cs (table cs) .lg2 (result cs (off g))

def check (d : KDecoded) (g : Nat) : Bool :=
  let cs := code d g
  let s := result cs (off g)
  let r := result cs (index d g)
  let p := factor d g
  producer cs (table cs) .lg2 s (index d g) &&
    Origin.stored cs (table cs) (store d g) 0 4 (value s (result cs (off g+1)) p r)

end Statistic

theorem stores {d : KDecoded} {g : Nat} (hd : decodeKernelText text = .ok d) (hg : g < 2) :
    Drain.check d g ∧ Statistic.check d g := by
  have h : (decodeKernelText text).toOption.map (fun d => (List.range 2).all fun g =>
      Drain.check d g && Statistic.check d g) = some true := by native_decide
  rw [hd] at h
  exact Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Option.some.inj h) g (List.mem_range.mpr hg))

#print axioms stores

end Lachesis.FA4.Out.Exact
