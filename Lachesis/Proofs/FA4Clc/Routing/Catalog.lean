import Proofs.FA4Clc.Routing.Alignment
import Proofs.FA4Clc.Routing.Slots

/-!
# Reading data labels relative to a cut

A site may be needed at either end of a hand-off. Its word and the
difference between its phase and the count at the cut suffice. The seat
is chosen by the actual participant, so these labels do not predict it.
The finite check compares the entries with the decoded instruction and
the schedule, including both halves of a named sync.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Front Exec.Protocol
open FA4 (Profile Thread Point)

def relative (d : LocalWord → Int) : FA4.Site → FA4.Site × Int
  | .init b n => (.init b n,0)
  | .arrive b m _ => (.arrive b 0 0,m - d (.mb b))
  | .expect b m => (.expect b 0,m - d (.mb b))
  | .load b m _ => (.load b 0 0,m - d (.mb b))
  | .commit b m => (.commit b 0,m - d (.mb b))
  | .wait b m => (.wait b 0,m - d (.mb b))
  | .bar j n w m _ => (.bar j n w 0 0,m - d (.bar j))

theorem relative_accepts (d : LocalWord → Int) (s : FA4.Site) (i : Instr Nat) :
    accepts (relative d s).1 i = accepts s i := by cases s <;> rfl

theorem relative_stamps (d : LocalWord → Int) (s : FA4.Site) :
    ((stamps (relative d s).1).map (Moment.add (fun _ => (relative d s).2))).map (Moment.add d) =
      stamps s := by
  cases s
  case' bar _ _ w _ _ => cases w
  all_goals
    simp [relative,stamps,FA4.Site.sends,FA4.Site.returns,localize,Moment.add]
    <;> omega

/-- The three K/V slots. Use a positive representative of the residue
so that the previous V is defined even on the wrap to slot zero. -/
def input (r pc : Nat) : Option (FA4.Site × Int) :=
  let a := 2*(r+6)
  let full := FA4.Site.ring 32
  let empty := FA4.Site.ring 56
  let diff := fun j : Nat => (↑(j/3) : Int) - ↑(a/3)
  match pc with
  | 446 => some (.wait 0 0,0)
  | 447 => some (.wait 16 0,0)
  | 452 => some (.expect 0 0,0)
  | 462 | 472 => some (.load 0 0 0,0)
  | 479 => some (.wait 8 0,0)
  | 480 | 719 => some (.wait 24 0,0)
  | 485 | 724 => some (.expect 8 0,0)
  | 496 | 506 => some (.load 8 0 0,0)
  | 815 => some (.wait 0 0,1)
  | 886 => some (.wait 8 0,1)
  | 1202 => some (.commit 16 0,0)
  | 1206 => some (.commit 24 0,0)
  | 414 | 553 => some (.wait (full a) 0,0)
  | 415 | 554 | 699 => some (.wait (empty a) 0,0)
  | 420 | 559 => some (.expect (full a) 0,0)
  | 434 | 444 | 574 | 584 => some (.load (full a) 0 0,0)
  | 511 | 593 => some (.wait (full (a+1)) 0,diff (a+1))
  | 512 | 594 | 708 => some (.wait (empty (a+1)) 0,diff (a+1))
  | 517 | 599 => some (.expect (full (a+1)) 0,diff (a+1))
  | 530 | 540 | 612 | 622 => some (.load (full (a+1)) 0 0,diff (a+1))
  | 717 => some (.wait (empty (a+2)) 0,diff (a+2))
  | 819 | 1019 => some (.wait (full a) 0,1)
  | 950 | 1187 => some (.commit (empty a) 0,0)
  | 965 | 1210 => some (.wait (full (a-1)) 0,diff (a-1)+1)
  | 1126 | 1305 => some (.commit (empty (a-1)) 0,diff (a-1))
  | _ => none

/-- Offsets for the two halves of S and O, the statistic exchanged
at each key and at the tail, and publication of each output half. -/
def catalog (a r pc : Nat) : Option (FA4.Site × Int) :=
  let g := a/4
  match pc with
  | 153 => some (.bar 0 0 true 0 0,0)
  | 173 => some (.bar 0 0 true 0 0,1)
  | 732 | 1363 | 5266 => some (.bar 2 416 true 0 0,0)
  | 1353 => some (.bar 2 416 true 0 0,1)
  | 5257 | 6655 => some (.bar 2 416 false 0 0,1)
  | 5271 | 5629 | 6215 => some (.arrive 96 0 0,0)
  | 5273 | 5859 | 6569 => some (.arrive 104 0 0,0)
  | 885 | 1084 => some (.commit 80 0,0)
  | 946 | 1183 => some (.commit 88 0,0)
  | 1449 | 2857 | 4271 => some (.wait (80+8*g) 0,1)
  | 2669 | 4083 | 5036 => some (.arrive (96+8*g) 0 0,0)
  | 2690 | 4104 | 5057 => some (.arrive (112+8*g) 0 0,0)
  | 966 | 1211 => some (.wait 96 0,0)
  | 1085 | 1260 => some (.wait 104 0,0)
  | 1003 | 1248 => some (.wait 112 0,0)
  | 1115 | 1290 => some (.wait 120 0,0)
  | 1259 => some (.commit 144 0,0)
  | 1301 => some (.commit 152 0,0)
  | 5872 => some (.wait 144 0,1)
  | 6224 => some (.wait 152 0,1)
  | 2056 | 3469 | 4486 | 5211 => some (.bar (3+a) 64 false 0 0,0)
  | 5392 | 5400 | 5864 => some (.bar (3+a%4) 64 true 0 0,0)
  | 5395 | 5630 | 6217 => some (.bar (7+a%4) 64 true 0 0,0)
  | 5394 | 5403 | 5868 => some (.arrive 192 0 0,0)
  | 5396 | 5632 | 6220 => some (.arrive 200 0 0,0)
  | 1446 | 5256 => some (.wait (192+8*g) 0,0)
  | 2697 | 4110 | 5063 => some (.wait (192+8*g) 0,1)
  | 241 => some (.wait 208 0,1)
  | 254 => some (.wait 216 0,1)
  | 264 => some (.arrive 224 0 0,0)
  | 267 => some (.arrive 232 0 0,0)
  | 6216 => some (.arrive 208 0 0,0)
  | 6570 => some (.arrive 216 0 0,0)
  | 5873 => some (.wait 224 0,0)
  | 6225 | 6653 => some (.wait 232 0,0)
  | _ => input r pc

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}

def cursor (w : Work ℓ) (p : Point) := w.keyStart (p.outer-1) + p.inner

def Site (w : Work ℓ) (f : Profile ℓ runs) (t : Thread ℓ) (p : Point) (s : FA4.Site) :=
  t.1 = w.home ∧ marked w t.2 (f.wins t) p ∧
    catalog (t.2.val/32) (cursor w p%6) p.pc =
      some (relative (base (p.outer-1) (cursor w p)) s)

end Lachesis.FA4Clc.Proof.Routing
