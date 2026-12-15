import Proofs.FA4Clc.Routing.Clock

/-!
# A row for each visit to a key, a tail, or the final drain

The peeled key counts once even when the signed upper bound is zero
or negative. Key counts build up across response tiles. A tail adds
one turn to each statistics exchange and none to either matrix ring.
-/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Flow.Barriers Front Mailbox
open FA4 (Thread)

namespace Work

variable {ℓ : KLaunch} (w : Work ℓ)

/-- Number of keys already visited by the CTA at entry to tile i. -/
def keyStart : Nat → Nat
  | 0 => 0
  | i+1 => keyStart i + 1 + w.extra i

theorem keyStart_le {i j : Nat} (h : i ≤ j) : w.keyStart i ≤ w.keyStart j := by
  induction j,h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [keyStart]; omega

theorem earlier_key {i j z : Nat} (h : i < j) (hz : z < 1+w.extra i) :
    w.keyStart i + z < w.keyStart j := by
  have e := w.keyStart_le (show i+1 ≤ j from h)
  rw [keyStart] at e
  omega

theorem earlier_stat {i j z : Nat} (h : i < j) (hz : z ≤ 1+w.extra i) :
    w.keyStart i + i + z < w.keyStart j + j := by
  have e := w.keyStart_le (show i+1 ≤ j from h)
  rw [keyStart] at e
  omega

end Work

namespace Routing

variable {ℓ : KLaunch} (g : Schedule Cut LocalWord Nat) (w : Work ℓ) (t : Nat) (elect : Bool)

/-- z = 0 labels entry to a tile. z = 1 + extra labels its tail. -/
def checkpoint (i : Nat) : Nat → Cut
  | 0 => if i = 0 then .boot else .outer (i%2) (w.keyStart i%6)
  | z+1 => .inner (i%2) ((w.keyStart i + (z+1))%6)

def after (i : Nat) : Nat → Cut
  | 0 => checkpoint w i 1
  | z+1 => if z < w.extra i then checkpoint w i (z+2) else checkpoint w (i+1) 0

def visit (i z : Nat) :=
  row g t elect (checkpoint w i z) (after w i z) i (w.keyStart i + z)

def tile (i : Nat) :=
  (List.range (w.extra i+2)).flatMap (visit g w t elect i)

def drain (i : Nat) := row g t elect (checkpoint w i 0) .exit i (w.keyStart i)

private theorem inside (i z : Nat) :
    refinement.project (w.inside i (w.keyStart i) z) = checkpoint w i (z+1) := by
  simp only [Flow.Barriers.Walk.Refinement.project,refinement,Work.inside,Work.atCut,Work.part,
    checkpoint,show w.keyStart i + (z+1) = w.keyStart i + 1 + z by omega]
  split_ifs <;> rfl

private theorem enter (i : Nat) :
    refinement.project (w.entering i (w.keyStart i)) = checkpoint w i 0 := by
  cases i <;> rfl

private theorem chunk (i z n : Nat) (endKey : z+n = w.extra i) (xs : List Work.Stop) :
    rows g t elect (checkpoint w i (z+1)) i (w.keyStart i + (z+1))
      ((w.chunk i (w.keyStart i) z n xs).map refinement.project) =
      (List.range' (z+1) (n+1)).flatMap (visit g w t elect i) ++
      rows g t elect (checkpoint w (i+1) 0) (i+1) (w.keyStart (i+1)) (xs.map refinement.project) := by
  induction n generalizing z with
  | zero =>
    rw [Nat.add_zero] at endKey
    subst z
    rw [Work.chunk,List.map_cons,← show w.keyStart (i+1) = w.keyStart i+1+w.extra i from rfl,enter,rows]
    have eq : w.keyStart i + (w.extra i+1) = w.keyStart (i+1) := by rw [Work.keyStart]; omega
    simp [visit,after,eq,checkpoint,tileStep,keyStep,List.range'_succ]
  | succ n ih =>
    have step := ih (z+1) (by omega)
    have lt : z < w.extra i := by omega
    rw [Work.chunk,List.map_cons,inside,rows,List.range'_succ,List.flatMap_cons]
    have head : row g t elect (checkpoint w i (z+1)) (checkpoint w i (z+2))
        i (w.keyStart i + (z+1)) = visit g w t elect i (z+1) := by
      simp only [visit,after,ite_eq_left lt]
    rw [List.append_assoc,← head]
    exact congrArg (List.append _) step

private theorem path (i n : Nat) :
    rows g t elect (checkpoint w i 0) i (w.keyStart i)
      ((w.path i (w.keyStart i) n).map refinement.project) =
      (List.range' i n).flatMap (tile g w t elect) ++ drain g w t elect (i+n) := by
  induction n generalizing i with
  | zero =>
    rw [Work.path,List.map_cons,rows]
    simp [rows,drain,show refinement.project w.halt = .exit from rfl]
  | succ n ih =>
    have head := chunk g w t elect i 0 (w.extra i) (Nat.zero_add _)
      (w.path (i+1) (w.keyStart (i+1)) n)
    rw [Work.path,List.map_cons,inside,rows,List.range'_succ,List.flatMap_cons]
    change visit g w t elect i 0 ++
      rows g t elect (checkpoint w i 1) i (w.keyStart i+1)
        ((w.chunk i (w.keyStart i) 0 (w.extra i) (w.path (i+1) (w.keyStart (i+1)) n)).map
          refinement.project) = _
    rw [head,ih,show i+n.succ = i+1+n by omega]
    simp only [tile,List.range_eq_range',List.range'_succ,List.flatMap_cons,List.append_assoc]

/-- The pulse list in Coordinates is an ordinary concatenation in
tile order, then key order, and finally the CTA's drain. -/
theorem per_tile {d : KDecoded} (checked : Checked d g) (ok : balanced g)
    (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Stream) (a : Thread ℓ) :
    let work := Work.ofStream (ℓ := ℓ) a.1 (v a.1)
    let won := elected (Blocks.wins (ℓ := ℓ) win a.1) a.2
    predicted (ℓ := ℓ) g win v a =
      (List.range (work.stream.extra+1)).flatMap (tile g work a.2 won) ++
      drain g work a.2 won (work.stream.extra+1) := by
  intro work won
  rw [predicted_rows checked ok]
  simpa only [List.range_eq_range',Nat.zero_add,route,Work.cuts,Work.route,checkpoint,Work.keyStart,ite_true] using
    path g work a.2 won 0 (work.stream.extra+1)

end Routing
end Lachesis.FA4Clc.Proof
