import Proofs.FA4.Flow.View

/-!
# The scalar records between softmax and correction

Each softmax lane owns a row. A correction lane reads one row from each
of the two groups of 128. The last iteration also exchanges a second
statistic in a separate array.
-/

namespace Lachesis.FA4.Stats

open Lachesis.Flow
open Cut (Frame)

structure Request where
  write : Bool
  row : Nat
  extra : Bool
  deriving DecidableEq, Repr

namespace Request

def lane (q : Request) := if q.write then q.row else 256+q.row%128

def addr (q : Request) := 284 + 4*q.row + 1024*q.extra.toNat

def pc (tail : Bool) (q : Request) : Nat :=
  if q.write then
    if tail then 3449+q.extra.toNat else 2741
  else if tail then 4032+360*(q.row/128)+q.extra.toNat
  else 3563+225*(q.row/128)

def call (q : Request) : Call :=
  ⟨if q.write then .store .shared 4 1 else .load (.sp .shared) 4 1,[.lit (1024+q.addr)]⟩

end Request

def rows (t : Nat) (extra : Bool) : List Request :=
  if t < 256 then [⟨true,t,extra⟩]
  else if t < 384 then [⟨false,t-256,extra⟩,⟨false,t-128,extra⟩]
  else []

def requests (a : Frame) : List Request :=
  match a.stage with
  | .loop => rows a.t false
  | .tail => rows a.t false ++ rows a.t true
  | _ => []

def handles (pc : Nat) : Tag → Bool
  | .load (.sp .shared) 4 1 => pc != 559
  | .store .shared 4 1 => true
  | _ => false

def inspect : Cut.Check := fun a l =>
  let qs := requests a
  let pc := Request.pc (a.stage == .tail)
  (qs.all fun q => l.any (fun z => z.1 == pc q) &&
    l.all fun z => z.1 != pc q || decide (z.2 = some q.call)) &&
  (l.all fun z => !(z.2.any fun c => handles z.1 c.tag) || qs.any fun q => z.1 == pc q)

end Lachesis.FA4.Stats
