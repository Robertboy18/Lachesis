import Proofs.FA4.Matrix.Links

/-!
# The visits to synchronization instructions

Associate barriers to the block whose data they carry. On the correction path one extra exchange per tile carries the final statistics, so its named-barrier phase has stride `keys + 1`.
-/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Protocol (Label)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Block ℓ c}

structure Soft (b : Block ℓ c) (t : Thread ℓ) : Prop where
  cta : t.1.val = c
  group : t.2.val/128 = b.g

structure Correction (c : Nat) (t : Thread ℓ) : Prop where
  cta : t.1.val = c
  group : t.2.val/128 = 2

namespace Block

variable (b : Block ℓ c)

theorem halves : b.g = 0 ∨ b.g = 1 := by have := b.hg; omega

def rung : Nat := b.tile*(keys ℓ+1) + b.z

def next (h : b.z+1 < keys ℓ) : Block ℓ c := {b with z := b.z+1, hz := h}

def commitS : Point := b.atKey (if b.z = 0 then 677 + 61*b.g else 875 + 99*b.g)
def waitS : Point := b.atKey (if b.z = 0 then 1176 else 2531)
def afterS : Point := b.atKey (if b.z = 0 then 1177 else 2532)

def barS : Point := b.atKey (if b.z = 0 then 1764 else 2742)
def barO : Point := b.afterKey (3562 + 225*b.g)

def ready : Point := b.atKey (if b.z = 0 then 2377 else 3291)
def warpP : Point := b.atKey (warpPC b.z)
def late : Point := b.atKey (if b.z = 0 then 2394 else 3308)

def waitP (last : Bool) : Point :=
  b.afterKey (if b.z+1 = keys ℓ then
      if last then 1038 + 42*b.g else 1001 + 49*b.g
    else if last then 794 + 112*b.g else 757 + 119*b.g)

def afterP (last : Bool) : Point :=
  b.afterKey ((if b.z+1 = keys ℓ then 1021 + 42*b.g else 777 + 112*b.g) + (if last then 20 else 0))

def commitO : Point := b.tail (1049 + 42*b.g)
def waitO : Point := b.tail (4038 + 360*b.g)
def afterO : Point := b.tail (4041 + 360*b.g)
def afterRescale : Point := b.afterKey (3571 + 229*b.g)
def releaseO : Point :=
  b.afterKey (if b.z+1 = keys ℓ then 4389 + 360*b.g else 3785 + 229*b.g)

end Block

section Labels

variable {pc j : Nat} {s : Site}

private theorem Engine.label (ht : Engine f c t) (b : Block ℓ c)
    (hs : Site.stage (keys ℓ) j pc 753 989)
    (ha : Site.mma (keys ℓ) b.tile j true pc = some s) :
    Label f t ⟨b.tile+1,j,pc⟩ s := by
  have := ht.warp
  have he : b.tile+1 ≤ passes ℓ c := b.ht
  simp only [Protocol.Label,siteAt,ht.cta,Nat.succ_ne_zero,he,↓reduceIte,Nat.add_sub_cancel,Site.tile,
    show ¬t.2.val < 256 by omega,show ¬t.2.val < 384 by omega,show t.2.val < 416 by omega,ht.wins,hs,ha]

private theorem Soft.label (ht : Soft b t) (hs : Site.stage (keys ℓ) b.z pc 2531 3449)
    (ha : Site.softmax (keys ℓ) b.tile b.z t.2 (f.wins t) pc = some s) : Label f t (b.atKey pc) s := by
  have := ht.group
  have := b.hg
  have he : b.tile+1 ≤ passes ℓ c := b.ht
  simp only [Block.atKey,Protocol.Label,siteAt,ht.cta,Nat.succ_ne_zero,he,↓reduceIte,Nat.add_sub_cancel,
    Site.tile,show t.2.val < 256 by omega,hs,ha]

private theorem Correction.label (ht : Correction c t) (b : Block ℓ c)
    (hs : Site.stage (keys ℓ) j pc 3562 4019)
    (ha : Site.correction (keys ℓ) b.tile j t.2 pc = some s) : Label f t ⟨b.tile+1,j,pc⟩ s := by
  have := ht.group
  have he : b.tile+1 ≤ passes ℓ c := b.ht
  simp only [Protocol.Label,siteAt,ht.cta,Nat.succ_ne_zero,he,↓reduceIte,Nat.add_sub_cancel,Site.tile,
    show ¬t.2.val < 256 by omega,show t.2.val < 384 by omega,hs,ha]

theorem Engine.commitS (ht : Engine f c t) (b : Block ℓ c) :
    Label f t b.commitS (.commit (80 + 8*b.g) b.phase) := by
  apply ht.label b
  · have := b.hz; have := b.hg
    unfold Site.stage
    split_ifs <;> omega
  · rcases b.halves with h | h <;> rw [h] <;> split <;> rfl

theorem Soft.waitS (ht : Soft b t) : Label f t b.waitS (.wait (80 + 8*b.g) (b.phase+1)) := by
  apply ht.label
  · have := b.hz
    unfold Site.stage
    split_ifs <;> omega
  · rw [← ht.group]
    split <;> rfl

theorem Soft.barS (ht : Soft b t) : Label f t b.barS (.bar (3+t.2.val/32) 64 false b.rung (t.2.val%32)) := by
  apply ht.label
  · have := b.hz
    unfold Site.stage
    split_ifs <;> omega
  · split <;> rfl

theorem Correction.barO (ht : Correction c t) (hz : b.z + 1 < keys ℓ) :
    Label f t b.barO (.bar (3 + 4*b.g + t.2.val/32%4) 64 true (b.next hz).rung (32+t.2.val%32)) := by
  apply ht.label b
  · have := b.hg
    unfold Site.stage
    split_ifs <;> omega
  · rcases b.halves with h | h <;> rw [h] <;> rfl

theorem Soft.ready (ht : Soft b t) : Label f t b.ready (.arrive (96+8*b.g) b.phase (t.2.val%128)) := by
  apply ht.label
  · have := b.hz
    unfold Site.stage
    split_ifs <;> omega
  · rw [← ht.group]
    split <;> rfl

theorem Soft.late (ht : Soft b t) (hw : f.wins t) :
    Label f t b.late (.arrive (112+8*b.g) b.phase (t.2.val/32%4)) := by
  apply ht.label
  · have := b.hz
    unfold Site.stage
    split_ifs <;> omega
  · rw [← ht.group,hw]
    split <;> rfl

theorem Engine.waitP (ht : Engine f c t) (b : Block ℓ c) (last : Bool) :
    Label f t (b.waitP last) (.wait ((if last then 112 else 96)+8*b.g) (b.phase+1)) := by
  apply ht.label b
  · have := b.hz; have := b.hg
    unfold Site.stage
    split_ifs <;> omega
  · rcases b.halves with h | h <;> rw [h] <;> cases last <;> split <;> rfl

theorem Engine.commitO (ht : Engine f c t) (b : Block ℓ c) :
    Label f t b.commitO (.commit (144+8*b.g) b.tile) := by
  apply ht.label b
  · unfold Site.stage
    split_ifs <;> omega
  · rcases b.halves with h | h <;> rw [h] <;> rfl

theorem Correction.waitO (ht : Correction c t) (b : Block ℓ c) :
    Label f t b.waitO (.wait (144+8*b.g) (b.tile+1)) := by
  apply ht.label b
  · unfold Site.stage
    split_ifs <;> omega
  · rcases b.halves with h | h <;> rw [h] <;> rfl

theorem Correction.releaseO (ht : Correction c t) (b : Block ℓ c) :
    Label f t b.releaseO (.arrive (96+8*b.g) (b.phase+1) (128+t.2.val%128)) := by
  apply ht.label b
  · have := b.hz; have := b.hg
    unfold Site.stage
    split_ifs <;> omega
  · rcases b.halves with h | h <;> rw [h] <;> split <;> rfl

end Labels

end Lachesis.FA4.Matrix
