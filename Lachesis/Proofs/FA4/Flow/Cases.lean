import Proofs.FA4.Flow.Header

/-!
# Finite instances of an inductive cut

The test is universal over thread IDs and branch outcomes. A stage uses only the residues observable by its role. The outer-loop assertion hides the key counters and the temporary variables for the following tile.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow

def period (t : Nat) : Nat :=
  if t < 256 then 2 else if t/32 = 12 ∨ t/32 = 14 then 6 else 1

def multi (t : Nat) : Bool := t < 416 || t/32 == 14

def corrector (t : Nat) : Bool := 256 ≤ t && t < 384

def Frame.advance (a : Frame) (go : Bool) : Frame :=
  match a.stage with
  | .entry => {a with stage := if go && a.t < 480 then .peel else .drain}
  | .drain => a
  | _ =>
    if a.stage = .tail ∨ a.t/32 = 13 then
      {a with stage := if go then .peel else .drain, i := (a.i+1)%2, first := false}
    else
      {a with stage := if go then .loop else .tail, u := (a.u+1)%period a.t,
              first := a.t/32 == 12 && a.stage == .peel}

def Frame.shift (a : Frame) : Nat → Term :=
  match a.stage with
  | .entry | .drain => Term.var
  | _ => if a.stage = .tail ∨ a.t/32 = 13 then nextTile else nextKey (a.stage == .peel)

def allowed (s : Stage) (x : Nat) : Bool :=
  s == .loop || x < 4 || (6 ≤ x && x ≤ 9) || 1024 ≤ x

def exitOK (code : Array Line) (b : Bank) (a : Frame) (go : Bool) (p : Path) : Bool :=
  (if a.stage = .drain then p.next == code.size else
    let z := a.advance go
    p.next == start a.t z.stage && realizes p.bank a.shift (allowed z.stage) (header b z)) &&
  p.log.all fun z => z.2.all fun c => c.tag != .dealloc ||
    (a.stage == .drain && p.log.all fun y => y.1 ≤ z.1 || y.2.all fun a => a.tag == .exit)

def stages (t : Nat) : List Stage :=
  if multi t then [.entry,.peel,.loop,.tail,.drain]
  else if t < 480 then [.entry,.peel,.drain] else [.entry,.drain]

def bitsFor (cond : Bool) : List Bool := if cond then [false,true] else [false]

def flags (s : Stage) (t : Nat) : Bool := corrector t && (s == .loop || s == .tail)

def Frame.Valid (a : Frame) (go b₀ b₁ : Bool) : Prop :=
  a.t < 512 ∧ a.stage ∈ stages a.t ∧
  a.i < (if a.stage = .entry then 1 else 2) ∧
  a.u < (if a.stage = .entry then 1 else period a.t) ∧
  a.first ∈ bitsFor (a.t/32 == 12 && (a.stage == .loop || a.stage == .tail)) ∧
  go ∈ bitsFor (a.stage != .drain) ∧
  b₀ ∈ bitsFor (flags a.stage a.t) ∧ b₁ ∈ bitsFor (flags a.stage a.t)

abbrev Inspection := Array Line → Frame → Bool → Bool → Bool → Log → Bool

/-- One setup traversal per thread supplies the candidate bindings for every stage.
Each path must produce the next header and pass the inspection on its own log. -/
def Checked (inspect : Inspection) (d : Front.KDecoded) : Bool :=
  let code := d.body.toArray
  (List.range 512).all fun t =>
  let b := setup code t
  [false,true].all fun w =>
  (stages t).all fun s =>
  (List.range (if s = .entry then 1 else 2)).all fun i =>
  (List.range (if s = .entry then 1 else period t)).all fun u =>
  (bitsFor (t/32 == 12 && (s == .loop || s == .tail))).all fun first =>
  (bitsFor (s != .drain)).all fun go =>
  (bitsFor (flags s t)).all fun b₀ =>
  (bitsFor (flags s t)).all fun b₁ =>
  let a := Frame.mk s t w i u first
  (checkPath code b a go b₀ b₁).any fun p =>
    exitOK code b a go p && inspect code a go b₀ b₁ p.log

theorem Checked.path {inspect : Inspection} {d : Front.KDecoded} (ht : Checked inspect d)
    {a : Frame} {go x y : Bool} (h : a.Valid go x y) :
    let code := d.body.toArray
    let b := setup code a.t
    ∃ p, checkPath code b a go x y = some p ∧ exitOK code b a go p ∧ inspect code a go x y p.log := by
  obtain ⟨t,s,i,u,f,g,x,y⟩ := h
  simp only [Checked, List.all_eq_true, List.mem_range, Option.any_eq_true, Bool.and_eq_true] at ht
  exact ht _ t a.win (by cases a.win <;> simp) _ s _ i _ u _ f _ g _ x _ y

end Lachesis.FA4.Cut
