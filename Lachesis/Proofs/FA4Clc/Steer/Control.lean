import Proofs.FA4Clc.Steer.Terms
import Proofs.Kit.Barriers.Walk.Closure
import Proofs.FA4Clc.Plan

/-! # Control refinement and live counter hints for the causal attention program -/

namespace Lachesis.FA4Clc.Proof

open Flow Flow.Barriers Flow.Barriers.Walk

inductive Part
  | entry | peel | masked | plain | answer (yes : Bool) | halt
  deriving DecidableEq, Repr

def follows : Part → List Part
  | .entry | .answer true => [.peel]
  | .peel | .masked => [.masked,.plain,.answer true,.answer false]
  | .plain => [.plain,.answer true,.answer false]
  | .answer false => [.halt]
  | .halt => []

abbrev Node := Part × Nat × Nat

def label : Node → Cut
  | (.entry,_) => .boot
  | (.answer _,i,k) => .outer i k
  | (.halt,_) => .exit
  | (_,i,k) => .inner i k

def advance (a : Node) (b : Part) : Node :=
  match b with
  | .answer _ => (b,(a.2.1+1)%2,a.2.2)
  | .halt => (b,0,0)
  | _ => (b,a.2.1,(a.2.2+1)%6)

def Part.iter (b : Part) := b == .masked || b == .plain

def Part.tail (b : Part) := b matches .answer _

def bit (b : Bool) := Term.lit b.toNat

def tests (a b : Part) : Rules :=
  let more := bit b.iter
  let nextPlain := if b == .masked then [] else [(lower (.var 16) (.lit 1),bit b.tail)]
  let inner := [(diff (inc (.var 20)) (.var 14),more),(diff (.var 20) minus2,more),
    (diff (inc (.var 22)) (.lit 4294967295),more)]
  match a with
  | .entry => [(first,.var 10),(initialPair,.var 17)]
  | .peel => [(lower (.var 12) (.lit 2),bit b.tail),(lower (.var 15) (.lit 1),bit (b != .masked))] ++ nextPlain
  | .masked => (diff (inc (.var 20)) (.var 15),bit (b == .masked)) :: inner ++ nextPlain
  | .plain => (diff (inc (.var 21)) (.var 16),more) :: inner
  | _ => []

def inputs (a b : Part) : InputsAt :=
  let response : Rules := match b with
    | .answer yes => (success,bit yes) :: restore
    | _ => []
  ⟨parameter,fun n => if b.tail && n == 1 then some (.var 4,.var 5) else none,
    tests a b ++ common ++ response⟩

def allow (b : Part) (n : Nat) :=
  n < 4 || 1024 ≤ n || n == 10 || n == 17 || (!b.tail && 11 ≤ n && n ≤ 16) ||
  (b.iter && (n == 20 || n == 22)) || (b == .plain && n == 21)

def update (a b : Part) (n : Nat) : Term :=
  match n with
  | 10 => if b.tail then .var 9 else .var 10
  | 17 => if b.tail then .var 19 else .var 17
  | 20 => if a == .peel then .lit 0 else inc (.var 20)
  | 21 => if a == .plain then inc (.var 21) else .lit 0
  | 22 => if a == .peel then neg else inc (.var 22)
  | _ => .var n

/-- Sole register hints. A stale number only drops information. -/
def present (b : Part) (d : Nat) (t : Term) : Term :=
  if b.tail then t.bind (fun n => .var (if n == 9 then 10 else if n == 19 then 17 else n)) else
  if b.iter then
    match d with
    | 462 | 772 | 2757 => .var 20
    | 4452 => .var 21
    | 5862 => .var 22
    | _ => t
  else t

def change (a b : Part) : Shift :=
  ⟨inputs a b,allow b,update a b,present b,b.tail.toNat⟩

def refinement : Refinement Cut Node :=
  ⟨.mb 2336,label,fun a => (follows a.1).map (advance a),fun a b => change a.1 b.1⟩

def root : Node := (.entry,0,0)

end Lachesis.FA4Clc.Proof
