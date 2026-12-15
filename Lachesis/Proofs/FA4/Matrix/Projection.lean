import Proofs.FA4.Matrix.Inspect

/-! # The three representative inner indices suffice for site membership -/

namespace Lachesis.FA4.Matrix

open Lachesis.Front
open Cut (Slice Frame)

private def Interval (k j z : Nat) : Prop :=
  0 < k ∧ ((j = 0 ∧ z = 0) ∨ (0 < j ∧ j < k ∧ z = 1) ∨ (j = k ∧ z = 2))

variable {n k t o j z pc : Nat} {s : Slice} {w : Bool}

private theorem tile_iff : tile (s.frame n k t w) ↔ 0 < s.o ∧ s.o ≤ n := by
  simp only [tile,Slice.frame,Slice.stage]
  split_ifs <;> simp <;> omega

private theorem interval (hs : s.Valid n k t) (hk : 0 < k) (ho : 0 < s.o) (hn : s.o ≤ n) :
    Interval k s.j (index (s.frame n k t w)) := by
  have := hs.2.1
  simp only [Interval,index,Slice.frame,Slice.stage,not_lt.mpr hn,
    Nat.ne_of_gt ho,↓reduceIte]
  split_ifs <;> simp_all; omega

private theorem Interval.product (h : Interval k j z) (ho : 0 < o) :
    ProductSite 2 ⟨1,z,pc⟩ ↔ ProductSite k ⟨o,j,pc⟩ := by
  unfold Interval at h
  cases he : (Part.ofPC pc).isPV
  · have hz : (z == 0) = (j == 0) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    simp only [ProductSite,key,Part.site,Part.pc,he,Bool.toNat_false,Nat.sub_zero,
      Bool.false_eq_true,↓reduceIte,hz,Point.mk.injEq]
    simp
    omega
  · by_cases hz : 0 < j
    · have heq : (z-1+1 == 2) = (j-1+1 == k) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
      simp only [ProductSite,key,Part.site,Part.pc,he,Bool.toNat_true,↓reduceIte,heq,Point.mk.injEq]
      simp
      omega
    · simp only [ProductSite,key,Part.site,he,Bool.toNat_true,Point.mk.injEq]
      simp
      omega

private theorem lower_op : pc < 3572 ↔ (Lane.ofPC t pc).op = .score ∨ (Lane.ofPC t pc).op = .pack := by
  unfold Lane.ofPC
  dsimp only
  split_ifs <;> simp <;> omega

private theorem Interval.transfer (h : Interval k j z) (ho : 0 < o) :
    LaneSite 2 t ⟨1,z,pc⟩ ↔ LaneSite k t ⟨o,j,pc⟩ := by
  unfold Interval at h
  have hzero : z = 0 ↔ j = 0 := by omega
  simp only [LaneSite,laneKey,lower_op (t := t), Lane.site, Lane.valid,Lane.pc,Point.mk.injEq]
  cases he : (Lane.ofPC t pc).op <;> simp [hzero] <;> omega

private theorem Interval.stage (h : Interval k j z) (lo hi : Nat) :
    Site.stage 2 z pc lo hi ↔ Site.stage k j pc lo hi := by
  unfold Interval at h
  unfold Site.stage
  split_ifs <;> omega

private theorem Interval.staging (h : Interval k j z) (a : Staging.Op) :
    (a.valid 2 t w z ∧ pc = a.pc z) ↔ (a.valid k t w j ∧ pc = a.pc j) := by
  unfold Interval at h
  have hzero : z = 0 ↔ j = 0 := by omega
  rcases a with ⟨⟨_⟩|⟨_|_⟩,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_|_,_⟩|_|_ <;>
    simp [Staging.Op.valid,Staging.Op.pc,Staging.Source.valid,Staging.Source.loadPC,hzero] <;> omega


section

variable {ℓ : KLaunch} {u : Thread ℓ}
  (hs : s.Valid (passes ℓ u.1) (keys ℓ) u.2)


include hs

theorem multiply_iff : multiply (s.frame (passes ℓ u.1) (keys ℓ) u.2 w) pc ↔ multiplyAt ℓ u w (s.pos pc) := by
  simp only [multiply,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,tile_iff,multiplyAt,Slice.pos]
  by_cases ht : 0 < s.o ∧ s.o ≤ passes ℓ u.1
  · rw [(interval (w := w) hs (keys_range ℓ).1 ht.1 ht.2).product ht.1]
    simp [Slice.frame,ht,and_left_comm,and_assoc]
  simp only [ht,false_and,false_iff,not_and]
  exact fun h _ _ hp => ht ⟨hp.1,h⟩

theorem transfer_iff : transfer (s.frame (passes ℓ u.1) (keys ℓ) u.2 w) pc ↔ transferAt ℓ u (s.pos pc) := by
  simp only [transfer,Bool.and_eq_true,decide_eq_true_eq,tile_iff,transferAt,Slice.pos]
  by_cases ht : 0 < s.o ∧ s.o ≤ passes ℓ u.1
  · rw [(interval (w := w) hs (keys_range ℓ).1 ht.1 ht.2).transfer ht.1]
    simp [Slice.frame,ht]
  simp only [ht,false_and,false_iff,not_and]
  exact fun h hp => ht ⟨hp.1,h⟩

theorem stageOp_iff {op : Staging.Op} :
    stageOp (s.frame (passes ℓ u.1) (keys ℓ) u.2 w) pc = some op ↔ Staging.Occurs ℓ u w (s.pos pc) op := by
  simp only [stageOp,Staging.site,tile_iff,Staging.Occurs,Slice.pos]
  by_cases ht : 0 < s.o ∧ s.o ≤ passes ℓ u.1
  · rw [ite_eq_left ht,Option.filter_eq_some_iff]
    simp only [decide_eq_true_eq,(interval (w := w) hs (keys_range ℓ).1 ht.1 ht.2).staging,ht.1,ht.2,true_and]
    exact ⟨And.right,fun ⟨h,e⟩ => ⟨e.symm ▸ Staging.Op.ofPC_pc h,h,e⟩⟩
  rw [ite_eq_right ht]
  simp only [reduceCtorEq,false_iff,not_and]
  exact fun ho hn => absurd ⟨ho,hn⟩ ht

theorem mustMark_iff : mustMark (s.frame (passes ℓ u.1) (keys ℓ) u.2 w) pc ↔ mandatory ℓ u (s.pos pc) := by
  simp only [mustMark,Bool.and_eq_true,tile_iff,mandatory,Slice.pos]
  by_cases ht : 0 < s.o ∧ s.o ≤ passes ℓ u.1
  · have h := interval (w := w) hs (keys_range ℓ).1 ht.1 ht.2
    have hend : index (s.frame (passes ℓ u.1) (keys ℓ) u.2 w) = 2 ↔ s.j = keys ℓ := by unfold Interval at h; omega
    split_ifs <;> simp only [*,decide_eq_true_eq,h.stage,↓reduceIte,true_and] <;> rfl
  simp only [ht,false_and,false_iff,not_and]
  exact fun ho hn => absurd ⟨ho,hn⟩ ht

end

end Lachesis.FA4.Matrix
