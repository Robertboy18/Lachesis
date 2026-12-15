import Proofs.Kit.Barriers.Program.Participants
import Proofs.Kit.Barriers.Program.Slice
import Proofs.FA4Clc.Attention
import Front.Prog

/-!
# The control directions that the loop and value proof owes

Conditions on parameters, ballots and responses are taken from the
edge's route, never sampled. Election and lane tests are computed.
-/

namespace Lachesis.FA4Clc.Proof

open Flow.Barriers Exec.Protocol

def wide (w : LocalWord) := decide (32 ≤ (mode w).slots)

def seatCount (win : Bool) (t : Nat) (w : LocalWord) (_n : Nat) (u : Upd) : Nat :=
  if wide w then 1
  else if w = .mb 2336 ∧ u = .mb 1 16 then (t%32 == 0).toNat
  else win.toNat

def offsets := (List.range 30).map (fun j => 8*j)

def seed (win : Bool) (t : Nat) (q : Cut) (xs : List Pulse) :=
  if q = .boot ∧ t < 32 ∧ win then
    let init (b : Nat) := Pulse.init b (match mode (.mb b) with | .mb n => n | _ => 1)
    let inits := offsets.map init
    inits ++ (xs.take 2 ++ [init 2336,init 2344] ++ xs.drop 2)
  else xs

def inputBytes (a : Nat) :=
  if a ∈ [5,6,7].map (fun i => Front.paramGeneric + 2^18*(i+1)) then some 16384 else none

def lane (win : Bool) (t : Nat) (routes : Cut → Cut → List Route) : Lane Cut where
  inp := ⟨1024,512,inputBytes,win,0,
    requestSources (.mb 2336) (.mb 2344)⟩
  start := ⟨0,[(0,t)]⟩
  role := t/32
  seats := seatCount win t
  insertInits := seed win t
  routes := routes
  last := (· == .exit)

def crew (routes : Cut → Cut → List Route) : Crew Cut :=
  ⟨16, fun _ => 32, fun a i win => lane win (32*a+i) routes⟩

def routes (q r : Cut) : List Route :=
  let done := r == .exit
  let tail := r matches .outer ..
  let paths := if (q matches .inner ..) && (r matches .inner ..) then [false,true] else [false]
  paths.map fun a => fun
    | 316 | 333 | 693 | 1351 | 5250 | 6652 => some (!done)
    | 547 | 958 | 4253 | 5398 => some tail
    | 630 | 1198 | 5202 | 5862 => some (!tail)
    | 2836 => some (tail || a)
    | 4250 => some (!tail && !a)
    | _ => none

def directed (routes : Cut → Cut → List Route) (pc : Nat) :=
  (routes .boot .exit).any fun r => (r pc).isSome

end Lachesis.FA4Clc.Proof
