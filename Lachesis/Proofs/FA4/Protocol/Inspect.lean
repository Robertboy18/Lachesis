import Proofs.FA4.Flow.View
import Proofs.FA4.Protocol.Trace

/-!
# Checking a barrier trace within one interval

A labelled instruction has to occur on the selected path. Conversely
every barrier operand on that path is checked against its label, including
the completion address of a tensor copy.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Flow
open Site
open Cut (Slice Frame Stage period)

def part (pc lo hi : Nat) : Stage :=
  if pc < lo then .peel else if pc < hi then .loop else .tail

def finish (a : Frame) (pc : Nat) : Option Site :=
  if pc ≤ 547 then drain a.u 1 a.t a.win pc
  else if pc = 3455 then drain (a.u+a.i) 0 a.t a.win pc
  else drain a.i 0 a.t a.win pc

def middle (a : Frame) (pc : Nat) : Option Site :=
  if a.t < 256 then
    if a.stage = part pc 2531 3449 then softmax 0 a.i a.u a.t a.win pc else none
  else if a.t < 384 then
    if a.stage = part pc 3562 4019 then correction 0 a.i a.u a.t pc else none
  else if a.t < 416 then
    if a.stage = part pc 753 989 then mma 0 a.i (a.u+6) a.win pc else none
  else if a.t < 448 then
    if a.stage = .peel then epilogue a.i a.t pc else none
  else if a.t < 480 then
    if a.stage = part pc 428 509 then loader 0 a.i a.u a.win pc else none
  else none

def action (a : Frame) (pc : Nat) : Option Act :=
  (if a.stage = .entry then entry a.t a.win pc
   else if a.stage = .drain then finish a pc else middle a pc).map Site.act

def plain : Tag → Bool
  | .fence .. | .tcWait .. | .groupCommit .. | .asyncWait .. => true
  | _ => false

def handles : Tag → Bool
  | .init | .arrive | .parity | .bar .. | .commit => true
  | tag => plain tag

def basic (c : Call) : Option Act → Bool
  | some (.init b k) => decide (b%8 = 0 ∧ b < 240 ∧ 0 < k ∧ k < 2^20 ∧
      c = ⟨.init,[.lit (1024+b),.lit k]⟩)
  | some (.arrive b n tx) => decide (b%8 = 0 ∧ b < 240 ∧ n = 1 ∧ tx < 2^32 ∧
      c = ⟨.arrive,[.lit (1024+b),.lit n,.lit tx]⟩)
  | some (.wait b p) => decide (b%8 = 0 ∧ b < 240 ∧ p < 2 ∧
      c = ⟨.parity,[.lit (1024+b),.lit p]⟩)
  | some (.commit b) => decide (b%8 = 0 ∧ b < 240 ∧ c = ⟨.commit,[.lit (1024+b)]⟩)
  | some (.bar id k w) => decide (id < 16 ∧ k < 2^32 ∧ k%32 = 0 ∧ (k = 0 → w = true) ∧
      c = ⟨.bar w,[.lit id,.lit k]⟩)
  | some (.load _) => false
  | none => plain c.tag

def other (c : Call) (a : Option Act) : Bool :=
  if c.tag = .loadBox then
    match c.args with
    | _::_::(.lit mb)::_ => decide (a = some (.load (mb-1024)))
    | _ => false
  else a.isNone

def check (a : Option Act) : Option Call → Bool
  | none => a.isNone
  | some c => if handles c.tag then basic c a else other c a

open Site in
def candidates : List Nat :=
  (List.range 4803).filter fun pc =>
    (entry 0 true pc).isSome || (entry 256 true pc).isSome || (entry 384 true pc).isSome ||
    (drain 0 1 0 true pc).isSome || (drain 0 1 256 true pc).isSome ||
    (drain 0 1 384 true pc).isSome || (drain 0 1 448 true pc).isSome ||
    (loader 1 0 0 true pc).isSome || (mma 1 0 0 true pc).isSome ||
    (softmax 1 0 0 0 true pc).isSome || (correction 1 0 0 256 pc).isSome ||
    (epilogue 0 416 pc).isSome

def inspect : Cut.Check := fun a l =>
  (l.all fun z => check (action a z.1) z.2) &&
  (candidates.all fun pc => (action a pc).isNone || l.any fun z => z.1 == pc)

end Lachesis.FA4.Protocol
