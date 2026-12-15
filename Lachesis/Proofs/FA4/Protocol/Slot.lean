import Proofs.FA4.Protocol.Entry

/-!
# Inverting a phase and participant

The two quotients used here are over the number of key blocks and over
that number plus the tail. The ring numbers both halves of a block. The
inverse is used only at occupied positions, to recover the contributor of
a particular phase and seat from a return.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

inductive Slot
  | lane (t : Nat) (p : Point)
  | elect (warp : Nat) (p : Point)
  deriving DecidableEq, Repr

def Slot.Fits (t : Nat) (wins : Bool) (p : Point) : Slot → Prop
  | .lane t' p' => t = t' ∧ p = p'
  | .elect warp p' => t/32 = warp ∧ wins ∧ p = p'

/-- One thread per seat for named barriers. -/
def namedSlot (n k id m seat : Nat) : Slot :=
  if id = 0 then .lane seat entryPt
  else if id = 2 then
    if m = 0 then .lane seat ⟨0,0,if seat < 256 then 1114 else if seat < 384 then 3461 else 558⟩
    else .lane seat ⟨n+1,0,if seat < 256 then 3456 else if seat < 384 then 4800 else 1107⟩
  else
    let i := m/(k+1)
    let j := m%(k+1)
    if seat < 32 then
      .lane (32*(id-3)+seat) ⟨i+1,j,if j = 0 then 1764 else if j < k then 2742 else 3451⟩
    else
      .lane (256+32*((id-3)%4)+(seat-32))
        ⟨i+1,j,if id < 7 then (if j = 0 then 3556 else if j < k then 3562 else 4031)
          else (if j = 0 then 3559 else if j < k then 3787 else 4391)⟩

def copySlot (k r seat : Nat) : Slot :=
  let i := (r/2)/k
  let j := (r/2)%k
  let pick := fun a b c : Nat => if seat = 0 then a else if seat = 1 then b else c
  .elect 14 ⟨i+1,j,
    if r%2 = 0 then
      if j = 0 then pick 302 315 325 else pick 437 452 462
    else
      if j = 0 then pick 396 409 419 else pick 477 490 500⟩

def releaseSlot (k r : Nat) : Slot :=
  let i := (r/2)/k
  let j := (r/2)%k
  if r%2 = 0 then .elect 12 ⟨i+1,j,if j = 0 then 742 else 978⟩
  else .elect 12 ⟨i+1,j+1,if j+1 < k then 917 else 1095⟩

def sumSlot (k b m seat : Nat) : Slot :=
  let i := m/k
  let j := m%k
  let g := (b-96)%16/8
  if b < 96 then .elect 12 ⟨i+1,j,if b = 80 then (if j = 0 then 677 else 875)
    else (if j = 0 then 738 else 974)⟩
  else if b ≥ 112 then .elect (4*g+seat) ⟨i+1,j,if j = 0 then 2394 else 3308⟩
  else if seat < 128 then .lane (128*g+seat) ⟨i+1,j,if j = 0 then 2377 else 3291⟩
  else
    let u := (m-1)/k
    let v := (m-1)%k+1
    .lane (128+seat) (if m = 0 then ⟨0,0,if b = 96 then 3465 else 3467⟩
      else ⟨u+1,v,if b = 96 then (if v < k then 3785 else 4389)
        else (if v < k then 4014 else 4749)⟩)

def corrSlot (k b m seat : Nat) : Slot :=
  let i := m/(k+1)
  let j := m%(k+1)
  .lane (256+seat) <|
    if b = 192 then ⟨i+1,j,if j = 0 then 3558 else if j < k then 4015 else 4034⟩
    else if j < k then ⟨i+1,j+1,if j+1 < k then 3786 else 4030⟩
    else ⟨i+1,j,4394⟩

def slot (n k : Nat) (w : Word) (m j : Nat) : Slot :=
  match w with
  | .bar id => namedSlot n k id m j
  | .mb b =>
    if b = 0 then .elect 14 ⟨m+1,0,if j = 0 then 332 else if j = 1 then 342 else 352⟩
    else if b = 8 then .elect 14 ⟨m+1,0,if m = n then 553 else if j = 0 then 364 else if j = 1 then 375 else 385⟩
    else if b < 32 then .elect 12 ⟨m+1,k,if b = 16 then 992 else 996⟩
    else if b < 56 then copySlot k (3*m+(b-32)/8) j
    else if b < 80 then releaseSlot k (3*m+(b-56)/8)
    else if b < 128 then sumSlot k b m j
    else if b < 160 then .elect 12 ⟨m+1,k,if b = 144 then 1049 else 1091⟩
    else if b < 208 then corrSlot k b m j
    else if b < 224 then .lane (256+j) ⟨m+1,k,if b = 208 then 4390 else 4750⟩
    else .lane (416+j) ⟨m+1,0,if b = 224 then 220 else 223⟩

def Fits (n k t : Nat) (wins : Bool) (p : Point) (s : Site) : Prop :=
  match s.sends with
  | none => True
  | some (w,m,j) => (slot n k w m j).Fits t wins p

variable {n k i j t : Nat} {wins : Bool} {p : Point} {s : Site}

theorem quotient (i : Nat) (hj : j < k) : (i*k+j)/k = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < k), Nat.div_eq_of_lt hj, Nat.zero_add]

theorem remainder (i : Nat) (hj : j < k) : (i*k+j)%k = j := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem Fits.get {w : Word} {m seat : Nat} (h : Fits n k t wins p s)
    (hs : s.sends = some (w,m,seat)) : (slot n k w m seat).Fits t wins p := by
  simpa [Fits,hs] using h

theorem Slot.unique {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
    {t u : Thread ℓ} {p q : Point} {x : Slot} (hc : t.1 = u.1)
    (h : x.Fits t.2.val (f.wins t) p) (h' : x.Fits u.2.val (f.wins u) q) : t = u ∧ p = q := by
  cases x with
  | lane => exact ⟨Prod.ext hc (Fin.ext (h.1.trans h'.1.symm)),h.2.trans h'.2.symm⟩
  | elect => exact ⟨f.winner h.2.1 h'.2.1 hc (h.1.trans h'.1.symm),h.2.2.trans h'.2.2.symm⟩

end Lachesis.FA4.Protocol
