import Proofs.FA4.Staging.Batch

/-! # The matrix side of the Q, K and V hand-offs -/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (Label)
open Lachesis.FA4.Matrix (Execution Part)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {z : Nat} {a : Part} {b : Batch ℓ}

namespace Batch

def await (b : Batch ℓ) : Point :=
  match b.src with
  | .q g => ⟨b.i+1,0,607+71*g⟩
  | .kv false => ⟨b.i+1,b.z,if b.z = 0 then 611 else 810⟩
  | .kv true => ⟨b.i+1,b.z+1,if b.z+1 = keys ℓ then 1000 else 756⟩

def after (b : Batch ℓ) : Point :=
  match b.src with
  | .q g => ⟨b.i+1,0,665+61*g⟩
  | .kv false => ⟨b.i+1,b.z,if b.z = 0 then 665 else 863⟩
  | .kv true => ⟨b.i+1,b.z+1,if b.z+1 = keys ℓ then 1021 else 777⟩

def release (b : Batch ℓ) : Point :=
  match b.src with
  | .q g => ⟨b.i+1,keys ℓ,992+4*g⟩
  | .kv false => ⟨b.i+1,b.z,if b.z = 0 then 742 else 978⟩
  | .kv true => ⟨b.i+1,b.z+1,if b.z+1 = keys ℓ then 1095 else 917⟩

theorem positions (hu : b.used a z) (hz : z < keys ℓ) (hg : a.half < 2) (hj : a.j < 8) :
    b.await < b.after ∧ b.after < a.site (keys ℓ) b.i z ∧ a.site (keys ℓ) b.i z < b.release := by
  obtain ⟨i,w,s,h⟩ := b
  obtain ⟨v,g,k⟩ := a
  simp only [used] at hu
  change g < 2 at hg
  change k < 8 at hj
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change Point.Lt _ _ ∧ Point.Lt _ _ ∧ Point.Lt _ _
    simp [Point.Lt,await,after,release,Part.site,Part.pc,Part.code]
    split_ifs <;> omega
  · cases v <;>
      change Point.Lt _ _ ∧ Point.Lt _ _ ∧ Point.Lt _ _ <;>
      simp [Point.Lt,await,after,release,Part.site,Part.pc,Part.code] <;> split_ifs <;> omega

theorem engine (H : Execution d f G) (hi : b.i < passes ℓ t.1) (ht : t.2.val/32 = 12) (hw : f.wins t) :
    Label f t b.await (.wait b.full (b.phase+1)) ∧
    Label f t b.release (.commit b.empty b.phase) ∧
    f.Prior d t b.after ∧ Matrix.marker b.after.pc = some .after := by
  have label (p : Point) (s : Site) (ho : p.outer = b.i+1)
      (hs : Site.stage (keys ℓ) p.inner p.pc 753 989)
      (ha : Site.mma (keys ℓ) b.i p.inner true p.pc = some s) : Label f t p s := by
    have h : b.i+1 ≤ passes ℓ t.1 := hi
    simp only [Protocol.Label,siteAt,ho,h,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Site.tile,
      show ¬t.2.val < 256 by omega, show ¬t.2.val < 384 by omega, show t.2.val < 416 by omega,
      hw,hs,ha]
  have mark : Matrix.marker b.after.pc = some .after := by
    obtain ⟨i,z,s,h⟩ := b
    rcases s with g|(_|_)
    · have : g < 2 := h.1
      rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> rfl
    all_goals simp only [after]; split <;> rfl
  refine ⟨label _ _ ?_ ?_ ?_, label _ _ ?_ ?_ ?_,
    H.matrix.mandatory ⟨?_,?_,by rw [mark]; rfl,?_⟩,mark⟩
  · unfold await; split <;> rfl
  · obtain ⟨i,z,s,h⟩ := b
    rcases s with _|(_|_) <;> simp only [Source.valid,await,Site.stage] at h ⊢ <;> split_ifs <;> omega
  · obtain ⟨i,z,s,h⟩ := b
    rcases s with g|(_|_)
    · have : g < 2 := h.1
      rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> rfl
    · simp only [await]; split <;> rfl
    · have eq : 2*(i*keys ℓ+(z+1))-1 = 2*(i*keys ℓ+z)+1 := by omega
      simp only [await]; split <;> simp only [Site.mma,eq] <;> rfl
  · unfold release; split <;> rfl
  · obtain ⟨i,z,s,h⟩ := b
    rcases s with _|(_|_) <;> simp only [Source.valid,release,Site.stage] at h ⊢ <;> split_ifs <;> omega
  · obtain ⟨i,z,s,h⟩ := b
    rcases s with g|(_|_)
    · have : g < 2 := h.1
      rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> rfl
    · simp only [release]; split <;> rfl
    · have eq : 2*(i*keys ℓ+(z+1))-1 = 2*(i*keys ℓ+z)+1 := by omega
      simp only [release]; split <;> simp only [Site.mma,eq] <;> rfl
  · unfold after; split <;> exact Nat.succ_pos _
  · unfold after; split <;> exact hi
  · obtain ⟨i,z,s,h⟩ := b
    rcases s with _|(_|_) <;> simp [Source.valid,after,Site.stage] at h ⊢ <;> split_ifs <;> omega

end Batch
end Lachesis.FA4.Staging
