import Proofs.FA4Clc.Routing.Trajectory

/-!
# Phase numbers at cuts of the causal kernel

Count tiles and keys separately. Every completed key advances the two
interleaved K and V transfers. The statistics advance once more per tile.
A cut can split a phase, so the finite comparison counts seats. In the
causal body both corrections return their statistics in the same cut
(K:fa4-clc-causal:6275–6279, 6285–6288, 6516–6518).
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Exec.Protocol Flow.Barriers Front Mailbox
open FA4 (Thread)

/-- Whole phases at the start of the next tile or key. The ring also has
a remainder, accounted for in the seat count below. -/
def base (tiles keys : Nat) : LocalWord → Int
  | .bar j => if j < 3 then 0 else ↑(tiles+keys)
  | .mb b =>
    if b < 32 then tiles else if b < 80 then ↑(2*keys/3)
    else if b < 128 then keys else if b = 192 ∨ b = 200 then ↑(tiles+keys) else tiles

def residue : Cut → Nat
  | .inner _ u | .outer _ u => u
  | _ => 0

def tileStep : Cut → Nat
  | .outer .. => 1
  | _ => 0

def keyStep : Cut → Nat
  | .inner .. => 1
  | _ => 0

def delta (q r : Cut) (w : LocalWord) : Int :=
  base (tileStep r) (residue q + keyStep r) w - base 0 (residue q) w

/-- Two entry meetings and the opening allocator meeting are already
paid. Inside a tile Q is full and the last V release trails the loads.
Between tiles the correction lanes have donated the next 128 seats. -/
def residual (q : Cut) (w : LocalWord) : Int :=
  if q = .boot then 0 else
  let mid := q matches .inner ..
  match w with
  | .bar j => if j = 0 then 1024 else if j = 2 then 416 else 0
  | .mb b =>
    if b < 16 then if mid then 3 else 0
    else if 32 ≤ b ∧ b < 80 then
      let n := 2*(residue q+6)
      let a := (b-32)/8%3
      let past := if 56 ≤ b && mid then 1 else 0
      (Int.ofNat ((n+2-past-a)/3) - Int.ofNat (n/3)) * (mode w).slots
    else if b = 96 ∨ b = 104 then if mid then 0 else 128
    else 0

def words : List LocalWord :=
  ((List.range 11).erase 1).map .bar ++
  (shared.filter fun b => b < 128 || (144 ≤ b && b < 160) || 192 ≤ b).map .mb

def states : List Cut :=
  .boot :: .exit :: (List.range 2).flatMap fun i =>
    (List.range 6).flatMap fun k => [.outer i k,.inner i k]

def balanced (g : Schedule Cut LocalWord Nat) :=
  states.all fun q => (Proof.next q).all fun r =>
    let ps := g.between q r
    ps.all (fun p => decide (p.word ∈ words)) &&
      (r == .exit || words.all fun w =>
        Moment.after ps (residual q) w == residual r w + Moment.units g.mode (delta q r) w)

private def state (q : Cut) (i k : Nat) : Prop :=
  match q with
  | .boot => i = 0 ∧ k = 0
  | .outer a u | .inner a u => a = i%2 ∧ u = k%6
  | .exit => True

variable {g : Schedule Cut LocalWord Nat} {q r : Cut} {i k : Nat} {cs : List Cut}

private theorem listed (s : state q i k) : q ∈ states := by
  cases q with
  | boot | exit => simp [states]
  | outer a u | inner a u =>
    change a = i%2 ∧ u = k%6 at s
    have lo : a < 2 := by rw [s.1]; exact Nat.mod_lt i (by decide)
    have hi : u < 6 := by rw [s.2]; exact Nat.mod_lt k (by decide)
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨a,List.mem_range.mpr lo,
        List.mem_flatMap.mpr ⟨u,List.mem_range.mpr hi,by simp⟩⟩))

private theorem next_state (s : state q i k) (e : r ∈ Proof.next q) :
    state r (i+tileStep r) (k+keyStep r) ∧ residue q = k%6 := by
  cases q with
  | boot =>
    change r ∈ [Cut.inner 0 1] at e
    obtain rfl := List.mem_singleton.mp e
    obtain ⟨rfl,rfl⟩ := s
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  | outer a u | inner a u =>
    change a = i%2 ∧ u = k%6 at s
    obtain ⟨rfl,rfl⟩ := s
    simp only [Proof.next,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl | rfl <;> simp [state,tileStep,keyStep,residue,Nat.mod_add_mod]
  | exit => simp [Proof.next] at e

private theorem next_base (h : residue q = k%6) (r : Cut) (i : Nat) (b : LocalWord) :
    delta q r b + base i k b = base (i+tileStep r) (k+keyStep r) b := by
  unfold delta
  rw [h]
  have step : keyStep r = 0 ∨ keyStep r = 1 := by cases r <;> simp [keyStep]
  have sixth : k%6 = 0 ∨ k%6 = 1 ∨ k%6 = 2 ∨ k%6 = 3 ∨ k%6 = 4 ∨ k%6 = 5 := by omega
  cases b <;> simp only [base] <;> split_ifs <;>
    first | omega | (rcases step with a|a <;> rcases sixth with b|b|b|b|b|b <;> omega)

private def counts (g : Schedule Cut LocalWord Nat) (q : Cut) (i k : Nat)
    (d : LocalWord → Int) :=
  q ≠ .exit → ∀ w ∈ words, d w = residual q w + Moment.units g.mode (base i k) w

private theorem forward (ok : balanced g) (s : state q i k) (e : r ∈ Proof.next q)
    {d : LocalWord → Int} (old : counts g q i k d) :
    (∀ p ∈ g.between q r, d p.word = residual q p.word + Moment.units g.mode (base i k) p.word) ∧
    counts g r (i+tileStep r) (k+keyStep r) (Moment.after (g.between q r) d) := by
  have active : q ≠ .exit := by intro he; simp [he,Proof.next] at e
  obtain ⟨use,invariant⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok q (listed s)) r e)
  refine ⟨fun p hp => old active _ (of_decide_eq_true (List.all_eq_true.mp use p hp)),?_⟩
  intro live w hw
  have h := eq_of_beq (List.all_eq_true.mp
    ((Bool.or_eq_true_iff.mp invariant).resolve_left (fun h => live (eq_of_beq h))) w hw)
  rw [Moment.after,Moment.units] at h
  have inc := next_base (next_state s e).2 r i w
  rw [Moment.after,old active _ hw,Moment.units,Moment.units,← inc,add_mul]
  omega

def row (g : Schedule Cut LocalWord Nat) (t : Nat) (elect : Bool)
    (q r : Cut) (i k : Nat) : List (Moment LocalWord) :=
  (Moment.scan g.mode (listen t elect) (g.between q r) (residual q)).map (Moment.add (base i k))

/-- Each row depends on the two finite cuts and the selected lane. Add
the two unbounded counters to recover the numbers in the script. -/
def rows (g : Schedule Cut LocalWord Nat) (t : Nat) (elect : Bool) :
    Cut → Nat → Nat → List Cut → List (Moment LocalWord)
  | _,_,_,[] => []
  | q,i,k,r::cs =>
    row g t elect q r i k ++ rows g t elect r (i+tileStep r) (k+keyStep r) cs

private theorem recover (ok : balanced g) (valid : ∀ w, (g.mode w).Valid)
    (t : Nat) (elect : Bool) (s : state q i k)
    (link : (q::cs).IsChain (fun a b => b ∈ Proof.next a))
    {d : LocalWord → Int} (old : counts g q i k d) :
    Moment.scan g.mode (listen t elect) (g.expand q cs) d = rows g t elect q i k cs := by
  induction cs generalizing q i k d with
  | nil => rfl
  | cons r cs ih =>
    obtain ⟨e,tail⟩ := List.isChain_cons_cons.mp link
    obtain ⟨agree,step⟩ := forward ok s e old
    rw [Schedule.expand,Moment.append,rows,row,
      Moment.scan_congr g.mode (listen t elect) (g.between q r) (d := d)
        (e := fun w => residual q w + Moment.units g.mode (base i k) w) agree,
      Moment.shift _ valid,ih (next_state s e).1 tail step]

theorem predicted_rows {d : KDecoded} {ℓ : KLaunch} (checked : Checked d g)
    (ok : balanced g) (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Stream) (t : Thread ℓ) :
    predicted (ℓ := ℓ) g win v t =
      rows g t.2 (elected (Blocks.wins (ℓ := ℓ) win t.1) t.2) .boot 0 0 (route (ℓ := ℓ) v t.1) := by
  have start : g.start = .boot := checked.ready.start
  rw [predicted,times,start]
  apply recover (q := .boot) (i := 0) (k := 0) ok checked.ready.valid _ _ ⟨rfl,rfl⟩
    (Work.legal (Work.ofStream (ℓ := ℓ) t.1 (v t.1))).1
  intro _ w _
  cases w <;> simp [residual,Moment.units,base]

end Lachesis.FA4Clc.Proof.Routing
