import Proofs.FA4.Point

/-!
# FA4's synchronization sites

`Site` keeps unbounded phase numbers. An arrival names its zero-based phase,
a parity wait the number of phases required. `Site.act` erases the annotation
to the arguments observed by the thread. All offsets are relative to the
dynamic shared segment. A warp's elected site belongs to its winning lane.
-/

namespace Lachesis.FA4

open Lachesis.Front

inductive Act
  | init (b count : Nat)
  | arrive (b count credit : Nat)
  | wait (b parity : Nat)
  | commit (b : Nat)
  | load (b : Nat)
  | bar (id count : Nat) (wait : Bool)
  deriving DecidableEq, Repr

inductive Site
  | init (b count : Nat)
  | arrive (b m seat : Nat)
  | expect (b m : Nat)
  | load (b m seat : Nat)
  | commit (b m : Nat)
  | wait (b m : Nat)
  | bar (id count : Nat) (wait : Bool) (m seat : Nat)
  deriving DecidableEq, Repr

def Site.act : Site → Act
  | .init b n => .init b n
  | .arrive b .. => .arrive b 1 0
  | .expect b _ => .arrive b 1 32768
  | .load b .. => .load b
  | .commit b _ => .commit b
  | .wait b m => .wait b ((m+1)%2)
  | .bar id n w .. => .bar id n w

namespace Site

def entry (t : Nat) (wins : Bool) (pc : Nat) : Option Site :=
  let init := fun b n => if t < 32 ∧ wins then some (.init b n : Site) else none
  match pc with
  | 50 => init 0 1
  | 51 => init 8 1
  | 58 => init 16 1
  | 59 => init 24 1
  | 64 => init 32 1
  | 65 => init 40 1
  | 66 => init 48 1
  | 73 => init 56 1
  | 74 => init 64 1
  | 75 => init 72 1
  | 80 => init 80 1
  | 81 => init 88 1
  | 89 => init 96 256
  | 90 => init 104 256
  | 95 => init 112 4
  | 96 => init 120 4
  | 103 => init 128 1
  | 104 => init 136 1
  | 109 => init 144 1
  | 110 => init 152 1
  | 116 => init 160 128
  | 117 => init 168 128
  | 122 => init 176 128
  | 123 => init 184 128
  | 131 => init 192 128
  | 132 => init 200 128
  | 137 => init 208 128
  | 138 => init 216 128
  | 145 => init 224 32
  | 146 => init 232 32
  | 148 => if t < 512 then some (.bar 0 0 true 0 t) else none
  | 558 => if t / 32 = 12 then some (.bar 2 416 true 0 t) else none
  | 1114 => if t < 256 then some (.bar 2 416 true 0 t) else none
  | 3461 => if t / 128 = 2 then some (.bar 2 416 true 0 t) else none
  | 3465 => if t / 128 = 2 then some (.arrive 96 0 (128+t%128)) else none
  | 3467 => if t / 128 = 2 then some (.arrive 104 0 (128+t%128)) else none
  | _ => none

/-- `r` interleaves K and V in the three-slot ring. -/
def ring (b r : Nat) := b + 8 * (r % 3)

def drain (n k t : Nat) (wins : Bool) (pc : Nat) : Option Site :=
  let release := fun r => if t / 32 = 14 then some (.wait (ring 56 r) (r/3) : Site) else none
  match pc with
  | 529 => release (2*(n*k))
  | 538 => release (2*(n*k)+1)
  | 547 => release (2*(n*k)+2)
  | 548 => if t / 32 = 14 then some (.wait 24 n) else none
  | 553 => if t / 32 = 14 ∧ wins then some (.expect 8 n) else none
  | 1107 => if t / 32 = 12 then some (.bar 2 416 true 1 t) else none
  | 3455 => if t < 256 then some (.wait (192+8*(t/128)) (n*(k+1))) else none
  | 3456 => if t < 256 then some (.bar 2 416 false 1 t) else none
  | 4798 => if t / 128 = 2 then some (.wait 232 n) else none
  | 4800 => if t / 128 = 2 then some (.bar 2 416 false 1 t) else none
  | _ => none

/-- The loader touches the full barrier as well as the empty one before each fill. -/
def loader (k i j : Nat) (wins : Bool) (pc : Nat) : Option Site :=
  let r := 2*(i*k+j)
  let elect := fun s : Site => if wins then some s else none
  match pc with
  | 296 | 431 => some (.wait (ring 32 r) (r/3))
  | 297 | 432 => some (.wait (ring 56 r) (r/3))
  | 302 | 437 => elect (.expect (ring 32 r) (r/3))
  | 315 | 452 => elect (.load (ring 32 r) (r/3) 1)
  | 325 | 462 => elect (.load (ring 32 r) (r/3) 2)
  | 326 => some (.wait 0 i)
  | 327 => some (.wait 16 i)
  | 332 => elect (.expect 0 i)
  | 342 => elect (.load 0 i 1)
  | 352 => elect (.load 0 i 2)
  | 358 => some (.wait 8 i)
  | 359 => some (.wait 24 i)
  | 364 => elect (.expect 8 i)
  | 375 => elect (.load 8 i 1)
  | 385 => elect (.load 8 i 2)
  | 390 | 471 => some (.wait (ring 32 (r+1)) ((r+1)/3))
  | 391 | 472 => some (.wait (ring 56 (r+1)) ((r+1)/3))
  | 396 | 477 => elect (.expect (ring 32 (r+1)) ((r+1)/3))
  | 409 | 490 => elect (.load (ring 32 (r+1)) ((r+1)/3) 1)
  | 419 | 500 => elect (.load (ring 32 (r+1)) ((r+1)/3) 2)
  | _ => none

/-- MMA handles K first, then alternates V of the previous block and K of
the current block. The tail handles V of the last block. -/
def mma (k i j : Nat) (wins : Bool) (pc : Nat) : Option Site :=
  let u := i*k+j
  let r := 2*u
  let commit := fun b m => if wins then some (.commit b m : Site) else none
  match pc with
  | 607 => some (.wait 0 (i+1))
  | 611 | 810 => some (.wait (ring 32 r) (r/3+1))
  | 677 | 875 => commit 80 u
  | 678 => some (.wait 8 (i+1))
  | 738 | 974 => commit 88 u
  | 742 | 978 => commit (ring 56 r) (r/3)
  | 756 | 1000 => some (.wait (ring 32 (r-1)) ((r-1)/3+1))
  | 757 | 1001 => some (.wait 96 u)
  | 794 | 1038 => some (.wait 112 u)
  | 876 | 1050 => some (.wait 104 u)
  | 906 | 1080 => some (.wait 120 u)
  | 917 | 1095 => commit (ring 56 (r-1)) ((r-1)/3)
  | 992 => commit 16 i
  | 996 => commit 24 i
  | 1049 => commit 144 i
  | 1091 => commit 152 i
  | _ => none

def softmax (k i j t : Nat) (wins : Bool) (pc : Nat) : Option Site :=
  let d := 8*(t/128)
  let u := i*k+j
  let v := i*(k+1)+j
  match pc with
  | 1175 => some (.wait (192+d) v)
  | 1176 | 2531 => some (.wait (80+d) (u+1))
  | 1764 | 2742 | 3451 => some (.bar (3+t/32) 64 false v (t%32))
  | 2377 | 3291 => some (.arrive (96+d) u (t%128))
  | 2394 | 3308 => if wins then some (.arrive (112+d) u (t/32%4)) else none
  | 2397 | 3309 => some (.wait (192+d) (v+1))
  | _ => none

def correction (k i j t pc : Nat) : Option Site :=
  let s := t%128
  let u := i*k+j
  let v := i*(k+1)+j
  match pc with
  | 3556 | 3562 | 4031 => some (.bar (3+t/32%4) 64 true v (32+t%32))
  | 3559 | 3787 | 4391 => some (.bar (7+t/32%4) 64 true v (32+t%32))
  | 3558 | 4015 | 4034 => some (.arrive 192 v s)
  | 3785 | 4389 => some (.arrive 96 u (128+s))
  | 3786 | 4030 => some (.arrive 200 (v-1) s)
  | 4014 | 4749 => some (.arrive 104 u (128+s))
  | 4038 => some (.wait 144 (i+1))
  | 4039 => some (.wait 224 i)
  | 4390 => some (.arrive 208 i s)
  | 4394 => some (.arrive 200 v s)
  | 4398 => some (.wait 152 (i+1))
  | 4399 => some (.wait 232 i)
  | 4750 => some (.arrive 216 i s)
  | _ => none

def epilogue (i t pc : Nat) : Option Site :=
  match pc with
  | 197 => some (.wait 208 (i+1))
  | 210 => some (.wait 216 (i+1))
  | 220 => some (.arrive 224 i (t%32))
  | 223 => some (.arrive 232 i (t%32))
  | _ => none

/-- The decoded PCs of a role have a preamble, loop and tail. -/
def stage (k j pc loop tail : Nat) : Prop :=
  if pc < loop then j = 0 else if pc < tail then 0 < j ∧ j < k else j = k

instance (k j pc lo hi : Nat) : Decidable (stage k j pc lo hi) := by unfold stage; split_ifs <;> infer_instance

def tile (k i j t : Nat) (wins : Bool) (pc : Nat) : Option Site :=
  if t < 256 then
    if stage k j pc 2531 3449 then softmax k i j t wins pc else none
  else if t < 384 then
    if stage k j pc 3562 4019 then correction k i j t pc else none
  else if t < 416 then
    if stage k j pc 753 989 then mma k i j wins pc else none
  else if t < 448 then
    if j = 0 then epilogue i t pc else none
  else if t < 480 then
    if stage k j pc 428 509 then loader k i j wins pc else none
  else none

end Site

def siteAt (n k t : Nat) (wins : Bool) (p : Point) : Option Site :=
  if p.outer = 0 then
    if p.inner = 0 then Site.entry t wins p.pc else none
  else if p.outer ≤ n then
    Site.tile k (p.outer-1) p.inner t wins p.pc
  else if p.outer = n+1 ∧ p.inner = 0 then Site.drain n k t wins p.pc
  else none

def roleAt (n k t : Nat) (wins : Bool) (p : Point) : Option Act :=
  (siteAt n k t wins p).map Site.act

def role (ℓ : KLaunch) (c t : Nat) (wins : Bool) (p : Point) : Option Act :=
  roleAt (passes ℓ c) (keys ℓ) t wins p

end Lachesis.FA4
