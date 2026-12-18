import Proofs.FA4.Protocol.Points
import Proofs.Kit.Protocol.Plan

/-!
# The barrier words and their disjoint footprints

The three kinds of protocol phase are selected by the word, independently
of the instruction that touches it. `Label.shape` checks that the sites
always have the right update, participant index and initialization count.
-/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Exec.Protocol

namespace Word

def Valid : Word → Prop
  | .mb b => b % 8 = 0 ∧ b < 240
  | .bar id => id < 16

def fp (c : Nat) : Word → List Loc
  | .mb b => mbFp c b
  | .bar id => if h : id < 16 then [.bar c ⟨id,h⟩] else []

def count (b : Nat) :=
  if b < 96 then 1 else if b < 112 then 256 else if b < 128 then 4
    else if b < 160 then 1 else if b < 224 then 128 else 32

def mode : Word → Mode
  | .mb b =>
    if b < 16 ∨ 32 ≤ b ∧ b < 56 then .transfer 2 16384
    else .mb (count b)
  | .bar i => if i = 0 then .bar 0 512 else if i = 2 then .bar 416 416 else .bar 64 64

theorem mode_valid (w : Word) : w.mode.Valid := by
  cases w with
  | mb b => simp only [mode,count]; split_ifs <;> simp [Mode.Valid]
  | bar i => simp only [mode]; split_ifs <;> simp [Mode.Valid]

theorem named (b : Nat) : (mb b).mode.named = false := by
  simp only [mode]; split_ifs <;> rfl

theorem bar_named (i : Nat) : (bar i).mode.named = true := by
  simp only [mode]; split_ifs <;> rfl

theorem init (b : Nat) :
    (mb b).mode.state 0 ∅ = .mbar (.fresh (count b)) := by
  simp only [mode]
  split
  · have he : count b = 1 := by unfold count; split_ifs <;> omega
    rw [he]
    rfl
  · rfl

theorem bar_init (i : Nat) : (bar i).mode.state 0 ∅ = .bar ⟨[], 0, (0, none), 0⟩ := by
  simp only [mode]; split_ifs <;> rfl

variable {w w' : Word} {l : Loc} {c c' b : Nat}

theorem byte (hw : Valid w) (c : Nat) : ∃ l, l ∈ fp c w := by
  cases w with
  | mb b => exact ⟨shared c (b+0), List.mem_map.mpr ⟨0,by simp,rfl⟩⟩
  | bar i => exact ⟨.bar c ⟨i,hw⟩, by simp [fp,show i < 16 from hw]⟩

theorem in_mb (hl : l ∈ fp c (.mb b)) : ∃ j, j < 8 ∧ shared c (b+j) = l := by
  simpa only [fp, mbFp, List.mem_map, List.mem_range] using hl

theorem protected_loc (hw : Valid w) (hl : l ∈ fp c w) : ¬OffWord l := by
  cases w with
  | mb b =>
    obtain ⟨j,hj,rfl⟩ := in_mb hl
    change b % 8 = 0 ∧ b < 240 at hw
    change ¬240 ≤ b+j
    omega
  | bar i =>
    simp [fp,show i < 16 from hw] at hl
    subst l; exact id

theorem inject (hw : Valid w) (hw' : Valid w') (hl : l ∈ fp c w) (hl' : l ∈ fp c' w') :
    c = c' ∧ w = w' := by
  cases w <;> cases w' <;>
    simp only [Valid, fp, mbFp, List.mem_map, List.mem_range, shared] at *
  · obtain ⟨j,hj,rfl⟩ := hl
    obtain ⟨j',hj',he⟩ := hl'
    simp only [Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at he
    simp only [Word.mb.injEq]
    omega
  · obtain ⟨_,_,rfl⟩ := hl
    simp [hw'] at hl'
  · obtain ⟨_,_,rfl⟩ := hl'
    simp [hw] at hl
  · simp [hw] at hl
    subst l
    simpa [hw'] using hl'

end Word

namespace Site

def word : Site → Word
  | .init b .. | .arrive b .. | .expect b .. | .load b .. | .commit b .. | .wait b .. => .mb b
  | .bar i .. => .bar i

def Shape (s : Site) : Prop :=
  s.word.Valid ∧ match s with
  | .init b n => n = Word.count b
  | .arrive b _ p => (.mb b : Word).mode = .mb (Word.count b) ∧ p < Word.count b
  | .expect b _ => (.mb b : Word).mode = .transfer 2 16384
  | .load b _ p => (.mb b : Word).mode = .transfer 2 16384 ∧ (p = 1 ∨ p = 2)
  | .commit b _ => (.mb b : Word).mode = .mb 1
  | .wait .. => True
  | .bar i count _ _ p =>
    let n := if count = 0 then 512 else count
    (.bar i : Word).mode = .bar count n ∧ p < n

theorem send_shape {s : Site} {w : Word} {m p : Nat} (hs : Shape s)
    (he : s.sends = some (w,m,p)) : s.word = w ∧ p < w.mode.slots := by
  cases s <;> simp [sends] at he <;> obtain ⟨rfl,rfl,rfl⟩ := he <;>
    simp only [Shape, word] at hs ⊢
  · rw [hs.2.1]; exact ⟨trivial,hs.2.2⟩
  · rw [hs.2]; exact ⟨trivial,by decide⟩
  · rw [hs.2.1]; rcases hs.2.2 with rfl|rfl <;> exact ⟨trivial,by decide⟩
  · rw [hs.2]; exact ⟨trivial,by decide⟩
  · rw [hs.2.1]; exact ⟨trivial,hs.2.2⟩

theorem wait_word {s : Site} {w : Word} {m : Nat} (he : s.returns = some (w,m)) :
    s.word = w := by
  cases s <;> simp [returns,word] at he ⊢
  · exact he.1
  · split at he <;> simp_all

end Site
end Lachesis.FA4
