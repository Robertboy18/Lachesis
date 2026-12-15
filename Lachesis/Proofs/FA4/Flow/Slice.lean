import Proofs.FA4.Flow.Cases

/-!
# Order of the intervals in a complete role

The pair of loop counters identifies an interval, independently of what the ballot or election does within it. Empty CTAs skip all tiles. The epilogue visits one interval per tile and the idle warp visits none.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow

structure Slice where
  o : Nat
  j : Nat
  deriving DecidableEq, Repr

namespace Slice

def first : Slice := ⟨0,0⟩
def last (n : Nat) : Slice := ⟨n+1,0⟩

def Valid (n k t : Nat) (s : Slice) : Prop :=
  s.o ≤ n+1 ∧ s.j ≤ k ∧ (0 < s.o → s.o ≤ n → t < 480) ∧
    (0 < s.j → 0 < s.o ∧ s.o ≤ n ∧ multi t)

def Le (s u : Slice) : Prop := s.o < u.o ∨ s.o = u.o ∧ s.j ≤ u.j
instance : LE Slice := ⟨Le⟩

def pos (s : Slice) (pc : Nat) : Point := ⟨s.o,s.j,pc⟩

def stage (n k : Nat) (s : Slice) : Stage :=
  if s.o = 0 then .entry else if n < s.o then .drain else
  if s.j = 0 then .peel else if s.j = k then .tail else .loop

def next (n k t : Nat) (s : Slice) : Slice :=
  if s.o = 0 then ⟨if t < 480 then 1 else n+1,0⟩
  else if multi t ∧ s.j < k then ⟨s.o,s.j+1⟩
  else ⟨s.o+1,0⟩

def frame (n k t : Nat) (w : Bool) (s : Slice) : Frame :=
  ⟨s.stage n k,t,w, if t < 480 then (s.o-1)%2 else 0,
    ((s.o-1)*k+s.j)%period t, t/32 == 12 && s.j == 1⟩

def go (n k t : Nat) (s : Slice) : Bool :=
  match s.stage n k with
  | .entry => decide (0 < n)
  | .drain => false
  | .peel => if t / 32 = 13 then decide (s.o < n) else decide (1 < k)
  | .loop => decide (s.j+1 < k)
  | .tail => decide (s.o < n)

variable {n k t pc q : Nat} {s u : Slice} {w : Bool}

theorem period_pos (t : Nat) : 0 < period t := by unfold period; split_ifs <;> decide

theorem first_valid (n k t : Nat) : first.Valid n k t := by simp [Valid, first]
theorem last_valid (n k t : Nat) : (last n).Valid n k t := by simp [Valid, last]

theorem from_first (s : Slice) : first ≤ s := by
  change Le first s
  simp only [first, Le]
  omega

theorem Valid.end_eq (hs : s.Valid n k t) (he : n < s.o) : s = last n := by
  obtain ⟨ho,hj,_,h⟩ := hs
  cases s
  simp only [last, mk.injEq] at *
  omega

theorem Valid.in_range (hs : s.Valid n k t) {ℓ : Front.KLaunch} {c l : Nat}
    (hn : n = passes ℓ c) (hk : k = keys ℓ) (hp : pc < l) : (s.pos pc).InRange ℓ c l := by
  obtain ⟨ho,hj,_,h⟩ := hs
  exact ⟨hp,hn ▸ ho,hk ▸ hj,fun he => by simp only [pos] at *; omega⟩

theorem Valid.next (hs : s.Valid n k t) (ha : s.o ≤ n) : (s.next n k t).Valid n k t := by
  unfold Valid Slice.next at *
  split_ifs <;> simp only <;> grind

theorem step (s : Slice) (n k t : Nat) :
    s.o < (s.next n k t).o ∨ s.o = (s.next n k t).o ∧ s.j < (s.next n k t).j := by
  unfold Slice.next
  split_ifs <;> simp_all

theorem Valid.next_le (hu : u.Valid n k t) (hsu : s ≤ u) (hne : s ≠ u) : s.next n k t ≤ u := by
  change Le s u at hsu
  change Le _ _
  cases s; cases u
  unfold Valid at hu
  simp only [Slice.next, Le, ne_eq, mk.injEq] at *
  split_ifs <;> simp only <;> grind

theorem step_le (h : s.next n k t ≤ u) :
    s.pos pc < u.pos q := by
  have := s.step n k t
  change Le _ _ at h
  change Point.Lt _ _
  simp only [Le,Point.Lt,pos] at *
  omega

theorem le_of_next (h : s.next n k t ≤ u) : s ≤ u := by
  have := s.step n k t
  change Le _ _ at h ⊢
  unfold Le at *
  omega

theorem Valid.frame (hs : s.Valid n k t) (ht : t < 512) {x y : Bool}
    (hx : x → flags (s.stage n k) t) (hy : y → flags (s.stage n k) t) :
    (s.frame n k t w).Valid (s.go n k t) x y := by
  obtain ⟨ho,hj,hwork,hinner⟩ := hs
  have hbit {a b : Bool} (h : a → b) : a ∈ bitsFor b := by
    cases a <;> cases b <;> simp_all [bitsFor]
  refine ⟨ht, ?_, ?_, ?_, hbit ?_, hbit ?_, hbit hx, hbit hy⟩
  · simp only [Slice.frame, stages, stage, multi, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at *
    split_ifs <;> try simp
    all_goals grind
  · by_cases he : s.o = 0
    · simp [Slice.frame, he, stage]
    · have hh : s.stage n k ≠ .entry := by simp [stage,he]; split_ifs <;> simp
      change (if t < 480 then (s.o-1)%2 else 0) < (if s.stage n k = .entry then 1 else 2)
      rw [ite_eq_right hh]; split <;> omega
  · by_cases he : s.o = 0
    · have hz : s.j = 0 := by omega
      simp [Slice.frame,he,hz,stage]
    · have hh : s.stage n k ≠ .entry := by simp [stage,he]; split_ifs <;> simp
      change _ < (if s.stage n k = .entry then 1 else period t)
      rw [ite_eq_right hh]
      exact Nat.mod_lt _ (period_pos _)
  · simp only [Slice.frame,stage,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
    split_ifs <;> try simp
    all_goals grind
  · simp only [go,Slice.frame]
    cases s.stage n k <;> simp

end Slice

end Lachesis.FA4.Cut
