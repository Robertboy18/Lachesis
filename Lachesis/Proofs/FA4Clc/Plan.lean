import Proofs.FA4Clc.Routes
import Proofs.Kit.Barriers.Description

/-!
# Phase graph for the causal loop

A cut tells the producer how many protocol operands of each winning
lane to read before switching to another edge. The order, words, tests,
updates, loop heads and live register values come from decoded code.
-/

namespace Lachesis.FA4Clc.Proof

open Flow.Barriers Exec.Protocol

def next : Cut → List Cut
  | .boot => [.inner 0 1]
  | .outer i u => [.inner i ((u+1)%6), .exit]
  | .inner i u => [.inner i ((u+1)%6), .outer ((i+1)%2) u]
  | .exit => []

def length (q r : Cut) (a : Nat) : Nat :=
  let peelSize := if a ≤ 12 then 6 else if a = 14 then 20 else 0
  match q,r with
  | .boot,_ =>
    4 + (if a ≤ 12 then 2 else 0) + (if 8 ≤ a ∧ a < 12 then 2 else 0) + peelSize
  | .outer ..,.inner .. => peelSize
  | .inner ..,.inner .. =>
    if a < 8 then 5 else if a < 12 then 8 else if a = 12 ∨ a = 14 then 10 else 0
  | .inner ..,.outer .. =>
    (if a < 8 then 1 else if a < 12 then 14 else if a = 12 then 10 else if a = 13 then 4 else 0) +
      (if a = 14 then 5 else 2)
  | _,_ => 0

def sketch : Sketch Cut :=
  { start := .boot, next := next, mode := mode
    leaders := (crew routes).leads
    length := length
    width := fun w _ => if wide w then 32 else 1 }

def description : Description Cut :=
  { sketch := sketch, control := directed routes, crew := crew routes
    valid := valid }

def budget : Budget := ⟨32,128,2048,512⟩

end Lachesis.FA4Clc.Proof
