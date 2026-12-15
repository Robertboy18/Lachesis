import Proofs.FA4.Staging.Window

/-!
# Reuse of shared input slots

The two query slots and the three key/value slots are disjoint. Within one slot the full phase identifies an entire batch, including the key or value in a shared K/V slot.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (Label)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {u : Nat} {b : Batch ℓ}

namespace Batch

variable {b' : Batch ℓ} {n : Nat}

private theorem key_eq {i i' z z' B : Nat} (hz : z < B) (hz' : z' < B)
    (h : i*B+z = i'*B+z') : i = i' ∧ z = z' := by
  rcases Nat.lt_trichotomy i i' with hi|rfl|hi
  · have := Nat.mul_le_mul_right B hi
    rw [Nat.succ_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right B hi
    rw [Nat.succ_mul] at this
    omega

theorem overlap (hl : b.base ≤ n) (hu : n < b.base+32768)
    (hl' : b'.base ≤ n) (hu' : n < b'.base+32768) :
    b.base = b'.base ∧ b.full = b'.full ∧ b.empty = b'.empty ∧ (b.phase = b'.phase → b = b') := by
  obtain ⟨i,z,s,h⟩ := b
  obtain ⟨i',z',s',h'⟩ := b'
  cases s <;> cases s' <;>
    simp only [base,full,empty,phase,Source.base,Source.full,Source.empty,Source.phase,
      Source.valid, Site.ring,Matrix.qBase,Matrix.kvBase] at h h' hl hl' hu hu' ⊢
  · rename_i g g'
    refine ⟨by omega,by omega,by omega,?_⟩
    intro he
    obtain rfl : i = i' := he
    obtain rfl : g = g' := by omega
    obtain rfl : z = z' := by omega
    rfl
  · omega
  · omega
  · refine ⟨by omega,by omega,by omega,?_⟩
    intro he
    rename_i v v'
    have hv : v.toNat < 2 := by cases v <;> decide
    have hv' : v'.toNat < 2 := by cases v' <;> decide
    obtain ⟨rfl,rfl⟩ := key_eq h h' (by omega : i*keys ℓ+z = i'*keys ℓ+z')
    have hv : v = v' := by cases v <;> cases v' <;> simp at * <;> omega
    subst v'
    rfl

def guard (b : Batch ℓ) (reuse : Bool) : Point :=
  let pc := match b.src with
    | .q g => 326+32*g
    | .kv false => if b.z = 0 then 296 else 431
    | .kv true => if b.z = 0 then 390 else 471
  ⟨b.i+1,b.z,pc + reuse.toNat⟩

theorem guard_lt (b : Batch ℓ) (reuse : Bool) (u : Nat) : b.guard reuse < b.load u := by
  refine Or.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩
  obtain ⟨i,z,(_|(_|_)),hv⟩ := b <;> cases reuse <;>
    simp only [guard,load,Op.point,Op.pc,Source.loadPC,Source.valid,
      Bool.toNat_false,Bool.toNat_true] at hv ⊢ <;> (try split_ifs) <;> omega

theorem loader (hi : b.i < passes ℓ t.1) (ht : t.2.val/32 = 14) (hw : f.wins t) (hu : u < 2) :
    Label f t (b.load u) (.load b.full b.phase (u+1)) ∧
    Label f t (b.guard false) (.wait b.full b.phase) ∧
    Label f t (b.guard true) (.wait b.empty b.phase) := by
  have label (pc : Nat) (s : Site) (hs : Site.stage (keys ℓ) b.z pc 428 509)
      (ha : Site.loader (keys ℓ) b.i b.z true pc = some s) :
      Label f t ⟨b.i+1,b.z,pc⟩ s := by
    have h : b.i+1 ≤ passes ℓ t.1 := hi
    simp only [Protocol.Label,siteAt,h,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Site.tile,
      show ¬t.2.val < 256 by omega, show ¬t.2.val < 384 by omega, show ¬t.2.val < 416 by omega,
      show ¬t.2.val < 448 by omega, show t.2.val < 480 by omega, hw,hs,ha]
  refine ⟨label _ _ ?_ ?_,label _ _ ?_ ?_,label _ _ ?_ ?_⟩
  all_goals
    obtain ⟨i,z,s,h⟩ := b
    rcases s with g|(_|_)
    · obtain ⟨hg,rfl⟩ := h
      rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
        rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> rfl
    all_goals
      change z < keys ℓ at h
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> by_cases hz : z = 0 <;>
        simp only [Op.pc,Source.loadPC,hz,↓reduceIte,Bool.toNat_true,Bool.toNat_false] <;> first | rfl | (unfold Site.stage; split_ifs <;> omega)

end Batch
end Lachesis.FA4.Staging
