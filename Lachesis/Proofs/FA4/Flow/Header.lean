import Proofs.FA4.Flow.Variables

/-!
# Five cuts per role

At the head of a tile and in the two key-block sections only two periodic counters survive. One counts tiles modulo two. The other counts key blocks across tiles modulo six, sufficient both for the three K/V slots and for the phases of every parity wait. The absolute counters survive as terms for address formation and loop tests.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow

inductive Stage where
  | entry | peel | loop | tail | drain
  deriving Repr, DecidableEq

structure Frame where
  stage : Stage
  t : Nat
  win : Bool
  i : Nat
  u : Nat
  first : Bool
  deriving Repr, DecidableEq

/-- Exits and back edges leave their intervals as soon as they execute. -/
def cuts (t : Nat) : Nat × Nat × Nat × Nat :=
  if t < 256 then (1175,2531,3449,3455)
  else if t < 384 then (3555,3562,4019,4798)
  else if t < 416 then (607,753,989,1106)
  else if t < 448 then (196,243,243,1111)
  else if t < 480 then (292,428,509,526)
  else (4801,4801,4801,4801)

def start (t : Nat) (s : Stage) : Nat :=
  let (peel,loop_,tail,drain) := cuts t
  match s with
  | .entry => 0
  | .peel => peel
  | .loop => loop_
  | .tail => tail
  | .drain => drain

def stop (t : Nat) (s : Stage) : Nat :=
  let (peel,loop_,tail,drain) := cuts t
  match s with
  | .entry => peel
  | .peel => loop_
  | .loop => tail
  | .tail => drain
  | .drain => 4803

def rules (a : Frame) (go b₀ b₁ : Bool) : Rules :=
  match a.stage with
  | .entry => startRules go ++ (keyRules false).take 1
  | .peel => if a.t / 32 = 13 then stepRules go else keyRules (!go)
  | .loop => loopRules go
  | .tail => if 256 ≤ a.t ∧ a.t < 384 then
      (skipRow 0 (a.t%128), Term.lit b₀.toNat) ::
      (skipRow 1 (a.t%128), Term.lit b₁.toNat) :: stepRules go
    else stepRules go
  | .drain => []

def settings (a : Frame) (go b₀ b₁ : Bool) : Config :=
  let cfg := config (a.stage == .entry) a.win (simplify (rules a go b₀ b₁)) b₀ b₁
  if a.stage = .loop ∧ 256 ≤ a.t ∧ a.t < 384 then cfg else {cfg with choose := fun _ => none}

def lit (d n : Nat) : Nat × Value := (d,some (.lit n))
def sym (d x : Nat) : Nat × Value := (d,some (.var x))

def init (t : Nat) : Bindings := [lit 0 t, sym 1 1, sym 2 2]

/-- Read-only registers can be taken directly from a traversal of setup. The induction check validates every such candidate on both the actual setup and the back edge. -/
def setup (code : Array Line) (t : Nat) : Bank :=
  let cfg := settings ⟨.entry,t,false,0,0,false⟩ true false false
  match walk cfg code (stop t .entry) 4803 0 (bank (init t)) with
  | some p => p.bank
  | none => ∅

def keep (b : Bank) (ds : List Nat) : Bindings :=
  ds.map fun d => (d,b[d]?.getD none)

def fixed (t : Nat) : List Nat :=
  if t < 256 then
    [12,21,29,767,768,781,783,786,787,788,789,790,793,797,801,802,803,804,805,807,809,811,813]
  else if t < 384 then
    [3,5,6,7,12,15,16,19,20,21,71,80,97,98,107,3662,3666,3668,3669,3676,3677,3683,3684,3694,
      3695,3699,3711,3712,3714,3724,3725,3726,3727,3728,3729,3730,3731,3732,3733,3734,3735,3736,
      3737,3738,3739,3740,3741,3742,3744,3745,3746,3747,3748]
  else if t < 416 then
    [21,23,29,52,61,70,71,80,458,465,467,468,469,470,471,472,473,474,485,487,489,490,491,492,493,495]
  else if t < 448 then [11,15,16,19,20,21,29,97,107,118,119,126,127,134,135,136,137,138,139,140]
  else [8,9,10,15,16,19,20,21,23,29,52,180,181,188,189,204,205,206,207,208,213,214,215]

def header (b : Bank) (a : Frame) : Bindings :=
  let t := a.t
  let i := a.i
  let u := a.u
  let v := i+u
  let ring := fun r => [lit 210 (r%3), lit 212 ((r/3+1)%2)]
  let hdr := a.stage == .peel
  match a.stage with
  | .entry => init t
  | .drain =>
    if t < 256 then lit 792 ((v+1)%2) :: keep b [29,781]
    else if t < 384 then lit 3664 ((i+1)%2) :: keep b [3695]
    else if t < 416 then keep b [29,458]
    else if t / 32 = 14 then lit 211 ((i+1)%2) :: ring (2*u) ++ keep b [23,29,207,208]
    else if t < 480 then keep b [29]
    else []
  | _ =>
    let dyn := if t < 256 then
        [sym 815 1, lit 792 ((v+hdr.toNat)%2), lit 814 (u%2)] ++
        (if hdr then [] else if a.stage == .loop then [(2456,none),sym 2457 4,(2458,none)]
          else [(1588,none),(2456,none)])
      else if t < 384 then
        [sym 112 1,lit 3664 ((i+1)%2),sym 3682 8,sym 3750 7,sym 3751 6,lit 3752 (i%2)] ++
        (if a.stage == .loop then [sym 3756 5] else [])
      else if t < 416 then
        [sym 496 1,lit 498 ((u+(!hdr).toNat)%2),lit 499 (i%2)] ++
        (if hdr then [lit 494 (2*u/3%2),lit 497 (2*u%3)] else
          [lit 514 0,lit 538 128,lit 567 ((2*u+5)%3),lit 569 ((2*u+5)/3%2),lit 570 (!a.first).toNat] ++
          (if a.stage == .loop then [sym 571 4] else []))
      else if t < 448 then
        [sym 132 8,sym 142 7,sym 143 6,lit 144 (i%2),sym 145 1]
      else
        [sym 194 8,lit 211 ((i+hdr.toNat)%2),sym 217 7,sym 218 6,sym 219 1] ++
        ring (2*u) ++ (if a.stage == .loop then [sym 343 4] else [])
    dyn ++ keep b (fixed t)

def checkPath (code : Array Line) (b : Bank) (a : Frame) (go b₀ b₁ : Bool) : Option Path :=
  walk (settings a go b₀ b₁) code (stop a.t a.stage) 4803 (start a.t a.stage) (bank (header b a))

end Lachesis.FA4.Cut
