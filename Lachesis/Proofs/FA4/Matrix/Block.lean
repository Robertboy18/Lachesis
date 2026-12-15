import Proofs.FA4.Matrix.Shared

/-!
# Naming a half-tile at a key block

Products, lane accesses and barrier phases use the same zero-based key index. In particular, the PV and correction points of block `z` are in iteration `z+1` of the trace.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front

structure Block (ℓ : KLaunch) (c : Nat) where
  tile : Nat
  z : Nat
  g : Nat
  ht : tile < passes ℓ c
  hz : z < keys ℓ
  hg : g < 2

variable {ℓ : KLaunch} {c : Nat} {b b' : Block ℓ c} {j k : Nat} {isO : Bool}

namespace Block

def phase (b : Block ℓ c) : Nat := b.tile * keys ℓ + b.z

def mul (b : Block ℓ c) (isO : Bool) (j : Nat) : Point :=
  Part.site ⟨isO,b.g,j⟩ (keys ℓ) b.tile b.z

def lane (b : Block ℓ c) (op : LaneOp) (j : Nat) : Point :=
  Lane.site ⟨op,b.g,j⟩ b.tile b.z

def atKey (b : Block ℓ c) (pc : Nat) : Point := ⟨b.tile+1,b.z,pc⟩

def afterKey (b : Block ℓ c) (pc : Nat) : Point := ⟨b.tile+1,b.z+1,pc⟩

def tail (b : Block ℓ c) (pc : Nat) : Point := ⟨b.tile+1,keys ℓ,pc⟩

theorem tile_before (h : b.tile < b'.tile) : b.phase < b'.phase := by
  have h' := Nat.mul_le_mul_right (keys ℓ) h
  rw [Nat.succ_mul] at h'
  have := b.hz
  unfold phase
  omega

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

theorem valid_product (b : Block ℓ c) (isO : Bool) (hj : j < 8) :
    ProductSite (keys ℓ) (b.mul isO j) := by
  let a : Part := ⟨isO,b.g,j⟩
  have hp := Part.ofPC_pc (a := a) b.hg hj (keys ℓ) b.z
  change ProductSite _ (a.site _ _ _)
  simp only [ProductSite, key, Part.site, hp, Nat.add_sub_cancel]
  exact ⟨Nat.succ_pos _, b.hg,hj,b.hz,trivial⟩

theorem at_mul (b : Block ℓ c) (isO : Bool) (hj : j < 8) :
    product (keys ℓ) (b.mul isO j) = Part.op ⟨isO,b.g,j⟩ (keys ℓ) b.tile b.z :=
  product_at (a := ⟨isO,b.g,j⟩) b.hg hj _ _ _

theorem valid_pack {t : Nat} (b : Block ℓ c) (ht : t/128 = b.g) (hj : j < 4) :
    LaneSite (keys ℓ) t (b.lane .pack j) ∧ (b.lane .pack j).pc < 3572 ∧
    laneCol t (b.lane .pack j).pc = 128*b.g+64+16*j ∧ laneN (b.lane .pack j).pc = 16 ∧
    laneStore (b.lane .pack j).pc = true := by
  have hp : (b.lane .pack j).pc < 3572 := by
    simp only [lane, Lane.site, Lane.pc]
    split_ifs <;> omega
  have hm (s : Nat) : Lane.ofPC s (b.lane .pack j).pc = ⟨.pack,s/128,j⟩ := by
    generalize h : (b.lane .pack j).pc = n
    simp only [lane, Lane.site, Lane.pc] at h
    rw [Lane.ofPC, ite_eq_right (by split_ifs at h <;> omega : ¬ n < 2355)]
    by_cases hz : b.z = 0
    · rw [ite_eq_left hz] at h
      rw [ite_eq_left (by split_ifs at h <;> omega : n < 2533)]
      apply congrArg (fun k => Lane.mk .pack (s/128) k)
      split_ifs at h <;> omega
    · rw [ite_eq_right hz] at h
      rw [ite_eq_right (by split_ifs at h <;> omega : ¬ n < 2533),
        ite_eq_right (by split_ifs at h <;> omega : ¬ n < 3269),
        ite_eq_left (by split_ifs at h <;> omega : n < 3572)]
      apply congrArg (fun k => Lane.mk .pack (s/128) k)
      split_ifs at h <;> omega
  refine ⟨?_,hp,?_,?_,?_⟩
  · simp only [LaneSite,hm,laneKey,hp,↓reduceIte,ht]
    exact ⟨Nat.succ_pos _, ⟨b.hz,b.hg,ht,hj⟩, by simp [lane,Lane.site]⟩
  · rw [laneCol,hm,ht]; rfl
  · rw [laneN,hm]; rfl
  · rw [laneStore,hm]; rfl

end Block

end Lachesis.FA4.Matrix
