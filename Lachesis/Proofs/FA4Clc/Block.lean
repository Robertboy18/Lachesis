import Proofs.FA4Clc.Routing.Rounds

/-!
# A half-tile at one key block

Each CTA has its own stream of query tiles. The two halves visit
the same keys. The statistics exchange has one extra turn per tile
to pass the final statistics.
-/

namespace Lachesis.FA4Clc.Proof

open Front
open FA4 (Point)

structure Block {ℓ : KLaunch} (w : Work ℓ) where
  tile : Nat
  z : Nat
  g : Nat
  ht : tile < w.stream.extra+1
  hz : z < 1+w.extra tile
  hg : g < 2

variable {ℓ : KLaunch} {w : Work ℓ}

def Work.drain (w : Work ℓ) (pc : Nat) : Point := ⟨w.stream.extra+2,0,pc⟩

namespace Block

variable (b : Block w)

def phase : Nat := w.keyStart b.tile + b.z
def rung : Nat := b.phase + b.tile

def atKey (pc : Nat) : Point := ⟨b.tile+1,b.z,pc⟩
def afterKey (pc : Nat) : Point := ⟨b.tile+1,b.z+1,pc⟩
def tail (pc : Nat) : Point := ⟨b.tile+1,1+w.extra b.tile,pc⟩

def softPC (peel masked plain : Nat) : Nat :=
  if b.z = 0 then peel else if b.z ≤ w.masks b.tile then masked else plain

def next (h : b.z+1 < 1+w.extra b.tile) : Block w := {b with z := b.z+1, hz := h}

theorem halves : b.g = 0 ∨ b.g = 1 := by have := b.hg; omega

theorem before_drain (pc : Nat) : b.tile + 1 < (w.drain pc).outer := Nat.succ_lt_succ b.ht

variable {b b' : Block w}

theorem tile_before (h : b.tile < b'.tile) : b.phase < b'.phase :=
  (w.earlier_key h b.hz).trans_le (Nat.le_add_right ..)

theorem phase_le (h : b.phase ≤ b'.phase) :
    b.tile < b'.tile ∨ b.tile = b'.tile ∧ b.z ≤ b'.z := by
  rcases Nat.lt_trichotomy b.tile b'.tile with ht | ht | ht
  · exact .inl ht
  · unfold phase at h
    rw [ht] at h
    exact .inr ⟨ht, by omega⟩
  · exact absurd (tile_before ht) (Nat.not_lt_of_ge h)

theorem phase_lt (h : b.phase < b'.phase) :
    b.tile < b'.tile ∨ b.tile = b'.tile ∧ b.z < b'.z := by
  rcases phase_le h.le with ht | ⟨ht,hz⟩
  · exact .inl ht
  · unfold phase at h
    rw [ht] at h
    exact .inr ⟨ht, by omega⟩

theorem phase_eq (h : b.phase = b'.phase) (hg : b.g = b'.g) : b = b' := by
  have h₁ := phase_le h.le
  have h₂ := phase_le h.ge
  have ht : b.tile = b'.tile := by omega
  have hz : b.z = b'.z := by omega
  cases b
  cases b'
  congr

end Block

end Lachesis.FA4Clc.Proof
