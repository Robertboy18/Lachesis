import Proofs.FA4Clc.Matrix.Sites
import Proofs.FA4Clc.Routing.Visits

/-!
# The matrix hand-offs in the checked lane table

The engine's S commit and both P arrivals belong to the key being
computed. The P waits and correction's other 128 arrivals occur one
key later. At the last key these are in the tail.
-/

namespace Lachesis.FA4Clc.Proof.Matrix

open Front
open FA4 (Point Profile Thread)
open Routing (catalog relative base keySite followingSite tailSite peel repeatKey tail prologue draining)

variable {ℓ : KLaunch} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {t : Thread ℓ} {p : Point} {s : FA4.Site}

private theorem key_bound (b : Block w) : b.z ≤ w.extra b.tile := by
  have := b.hz
  omega

private theorem soft (b : Block w) (group : t.2.val/128 = b.g) :
    t.2.val/32 < 8 ∧ t.2.val/32/4 = b.g := by
  have := b.hg
  omega

private theorem correction (group : t.2.val/128 = 2) :
    ¬t.2.val/32 < 8 ∧ t.2.val/32 < 12 := by omega

set_option maxHeartbeats 2000000 in
theorem Site.routing (hl : Site w f t p s) : Routing.Site w f t p s := by
  cases hl with
  | commitS b home warp wins =>
    refine keySite (i := b.tile) (z := b.z) home (Nat.le_of_lt_succ b.ht) (key_bound b) ?_ ?_
    · rcases b.halves with hg | hg <;> by_cases z : b.z = 0 <;>
        simp [Block.commitS,warp,wins,hg,z,peel,repeatKey]
    rcases b.halves with hg | hg <;> by_cases z : b.z = 0 <;>
      simp [hg,z,catalog,relative,base,Block.phase]
  | waitS b home group =>
    obtain ⟨lo,half⟩ := soft b group
    refine keySite (i := b.tile) (z := b.z) home (Nat.le_of_lt_succ b.ht) (key_bound b) ?_ ?_
    · by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
        simp [Block.softPC,z,m,peel,repeatKey,lo]
    rcases b.halves with hg | hg <;> by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
      simp [Block.softPC,z,m,hg,catalog,relative,base,Block.phase,half,group] <;> omega
  | barS b home group =>
    obtain ⟨lo,_⟩ := soft b group
    refine keySite (i := b.tile) (z := b.z) home (Nat.le_of_lt_succ b.ht) (key_bound b) ?_ ?_
    · by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
        simp [Block.softPC,z,m,peel,repeatKey,lo]
    by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
      simp [Block.softPC,z,m,catalog,relative,base,Block.rung,Block.phase,
        show ¬3+t.2.val/32 < 3 by omega] <;> omega
  | barO b home group more =>
    obtain ⟨lo,hi⟩ := correction group
    refine keySite (i := b.tile) (z := b.z+1) home (Nat.le_of_lt_succ b.ht) (by omega) ?_ ?_
    · rcases b.halves with hg | hg <;> simp [hg,lo,hi,repeatKey]
    rcases b.halves with hg | hg <;>
      simp [hg,catalog,relative,base,Block.rung,Block.phase,Block.next,
        show ¬3+t.2.val/32%4 < 3 by omega,show ¬7+t.2.val/32%4 < 3 by omega] <;> omega
  | ready b home group =>
    obtain ⟨lo,half⟩ := soft b group
    refine keySite (i := b.tile) (z := b.z) home (Nat.le_of_lt_succ b.ht) (key_bound b) ?_ ?_
    · by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
        simp [Block.softPC,z,m,peel,repeatKey,lo]
    rcases b.halves with hg | hg <;> by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
      simp [Block.softPC,z,m,hg,catalog,relative,base,Block.phase,half,group]
  | late b home group wins =>
    obtain ⟨lo,half⟩ := soft b group
    refine keySite (i := b.tile) (z := b.z) home (Nat.le_of_lt_succ b.ht) (key_bound b) ?_ ?_
    · by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
        simp [Block.softPC,z,m,peel,repeatKey,lo,wins]
    rcases b.halves with hg | hg <;> by_cases z : b.z = 0 <;> by_cases m : b.z ≤ w.masks b.tile <;>
      simp [Block.softPC,z,m,hg,catalog,relative,base,Block.phase,half,group]
  | waitP b last home warp =>
    refine followingSite (i := b.tile) (z := b.z) home (Nat.le_of_lt_succ b.ht) (key_bound b) ?_ ?_
    · rcases b.halves with hg | hg <;> cases last <;>
        by_cases endKey : b.z+1 = 1+w.extra b.tile <;>
        simp [hg,warp,endKey,repeatKey,tail]
    rcases b.halves with hg | hg <;> cases last <;>
      by_cases endKey : b.z+1 = 1+w.extra b.tile <;>
      simp [hg,endKey,catalog,relative,base,Block.phase]
  | commitO b home warp wins =>
    refine tailSite (i := b.tile) home (Nat.le_of_lt_succ b.ht) ?_ ?_
    · rcases b.halves with hg | hg <;> simp [hg,warp,wins,tail]
    rcases b.halves with hg | hg <;> simp [hg,catalog,relative,base]
  | waitO b home group =>
    obtain ⟨lo,hi⟩ := correction group
    refine tailSite (i := b.tile) home (Nat.le_of_lt_succ b.ht) ?_ ?_
    · rcases b.halves with hg | hg <;> simp [hg,lo,hi,tail]
    rcases b.halves with hg | hg <;> simp [hg,catalog,relative,base] <;> omega
  | releaseO b home group =>
    obtain ⟨lo,hi⟩ := correction group
    refine followingSite (i := b.tile) (z := b.z) home (Nat.le_of_lt_succ b.ht) (key_bound b) ?_ ?_
    · rcases b.halves with hg | hg <;> by_cases endKey : b.z+1 = 1+w.extra b.tile <;>
        simp [hg,lo,hi,endKey,repeatKey,tail]
    rcases b.halves with hg | hg <;> by_cases endKey : b.z+1 = 1+w.extra b.tile <;>
      simp [hg,endKey,catalog,relative,base,Block.phase]
  | engineIn home warp =>
    exact ⟨home,⟨rfl,by simp [prologue,warp]⟩,rfl⟩
  | softIn home group =>
    exact ⟨home,⟨rfl,by simp [prologue,show t.2.val/32 < 8 by omega]⟩,rfl⟩
  | correctionIn home group =>
    obtain ⟨lo,hi⟩ := correction group
    exact ⟨home,⟨rfl,by simp [prologue,lo,hi]⟩,rfl⟩
  | engineOut home warp =>
    exact ⟨home,Routing.marked_drain.mpr (by simp [draining,warp]),rfl⟩
  | softOut home group =>
    exact ⟨home,Routing.marked_drain.mpr (by simp [draining,show t.2.val/32 < 8 by omega]),rfl⟩
  | correctionOut home group =>
    obtain ⟨lo,hi⟩ := correction group
    exact ⟨home,Routing.marked_drain.mpr (by simp [draining,lo,hi]),rfl⟩

end Lachesis.FA4Clc.Proof.Matrix
