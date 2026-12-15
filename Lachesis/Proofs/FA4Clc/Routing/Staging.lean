import Proofs.FA4Clc.Routing.Rings

/-!
# The shared buffers in the lane table

A Q half lasts a tile. For the three interleaved slots a loader's
key determines both its guard and the phase of each of its two copies.
The engine receives that K at once and the corresponding V in the
next visit. Both halves of the output pass through the tail.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Front
open FA4 (Profile Thread Point)
open FA4.Site (ring)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {w : Work ℓ} {t : Thread ℓ} {i z g u : Nat}

theorem query_load (home : t.1 = w.home) (hi : i ≤ w.stream.extra)
    (warp : t.2.val/32 = 14) (won : f.wins t) (hg : g < 2) (hu : u < 2) :
    Site w f t ⟨i+1,0,462+34*g+10*u⟩ (.load (8*g) i (u+1)) ∧
    ∀ reuse : Bool, Site w f t ⟨i+1,0,446+33*g+reuse.toNat⟩
      (.wait ((if reuse then 16 else 0)+8*g) i) := by
  refine ⟨keySite home hi (Nat.zero_le _) ?_ ?_,
    fun reuse => keySite home hi (Nat.zero_le _) ?_ ?_⟩
  · rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> simp [peel,warp,won]
  · rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
      rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> simp [catalog,input,relative,base]
  · rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> cases reuse <;> simp [peel,warp,won]
  rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> cases reuse <;> simp [catalog,input,relative,base]

theorem query_use (home : t.1 = w.home) (hi : i ≤ w.stream.extra)
    (warp : t.2.val/32 = 12) (won : f.wins t) (hg : g < 2) :
    Site w f t ⟨i+1,0,815+71*g⟩ (.wait (8*g) (i+1)) ∧
    Site w f t ⟨i+1,1+w.extra i,1202+4*g⟩ (.commit (16+8*g) i) := by
  rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
    refine ⟨keySite home hi (Nat.zero_le _) ?_ ?_,tailSite home hi ?_ ?_⟩ <;>
    simp [peel,tail,warp,won,catalog,input,relative,base] <;> omega

set_option maxHeartbeats 800000 in
theorem ring_load (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (warp : t.2.val/32 = 14) (won : f.wins t) (v : Bool) (hu : u < 2) :
    let k := w.keyStart i + z
    let j := 2*k + v.toNat
    let copy := if v then (if z = 0 then 530 else 612) else (if z = 0 then 434 else 574)
    let guard := if v then (if z = 0 then 511 else 593) else (if z = 0 then 414 else 553)
    Site w f t ⟨i+1,z,copy+10*u⟩ (.load (ring 32 j) (j/3) (u+1)) ∧
    ∀ reuse : Bool, Site w f t ⟨i+1,z,guard+reuse.toNat⟩
      (.wait (ring (if reuse then 56 else 32) j) (j/3)) := by
  intro k j copy guard
  refine ⟨keySite home hi hz ?_ ?_,fun reuse => keySite home hi hz ?_ ?_⟩
  · rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;>
      cases v <;> by_cases head : z = 0 <;> simp [copy,head,warp,won,peel,repeatKey]
  · rcases (show u = 0 ∨ u = 1 by omega) with rfl|rfl <;> cases v <;> by_cases head : z = 0 <;>
      simp [k,j,copy,head,catalog,input,relative,ring_here,ring_next,base_full,next_phase] <;>
      simpa [head] using next_phase (w.keyStart i+z) 1
  · cases reuse <;> cases v <;> by_cases head : z = 0 <;>
      simp [guard,head,warp,won,peel,repeatKey]
  cases reuse <;> cases v <;> by_cases head : z = 0 <;>
    simp [k,j,guard,head,catalog,input,relative,ring_here,ring_next,base_full,base_empty,next_phase] <;>
    simpa [head] using next_phase (w.keyStart i+z) 1

theorem key_use (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (warp : t.2.val/32 = 12) (won : f.wins t) :
    let j := 2*(w.keyStart i + z)
    Site w f t ⟨i+1,z,if z = 0 then 819 else 1019⟩ (.wait (ring 32 j) (j/3+1)) ∧
    Site w f t ⟨i+1,z,if z = 0 then 950 else 1187⟩ (.commit (ring 56 j) (j/3)) := by
  intro j
  refine ⟨keySite home hi hz ?_ ?_,keySite home hi hz ?_ ?_⟩ <;>
    by_cases head : z = 0 <;>
    simp [j,head,warp,won,peel,repeatKey,catalog,input,relative,ring_here,base_full,base_empty] <;> omega

theorem value_use (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (warp : t.2.val/32 = 12) (won : f.wins t) :
    let j := 2*(w.keyStart i + z)+1
    Site w f t ⟨i+1,z+1,if z+1 = 1+w.extra i then 1210 else 965⟩ (.wait (ring 32 j) (j/3+1)) ∧
    Site w f t ⟨i+1,z+1,if z+1 = 1+w.extra i then 1305 else 1126⟩ (.commit (ring 56 j) (j/3)) := by
  intro j
  refine ⟨followingSite home hi hz ?_ ?_,followingSite home hi hz ?_ ?_⟩ <;>
    by_cases endKey : z+1 = 1+w.extra i <;>
    simp [j,endKey,warp,won,tail,repeatKey,catalog,input,relative,ring_past,base_full,base_empty,
      past_phase] <;> (have h := past_phase (w.keyStart i+z); simp at h; omega)

theorem correction (home : t.1 = w.home) (hi : i ≤ w.stream.extra)
    (group : t.2.val/128 = 2) (hg : g < 2) :
    Site w f t ⟨i+1,1+w.extra i,6216+354*g⟩ (.arrive (208+8*g) i (t.2.val%128)) ∧
    Site w f t ⟨i+1,1+w.extra i,5873+352*g⟩ (.wait (224+8*g) i) := by
  have lo : ¬t.2.val/32 < 8 := by omega
  have high : t.2.val/32 < 12 := by omega
  rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
    refine ⟨tailSite home hi ?_ ?_,tailSite home hi ?_ ?_⟩ <;>
    simp [tail,lo,high,catalog,relative,base]

theorem epilogue (home : t.1 = w.home) (hi : i ≤ w.stream.extra)
    (warp : t.2.val/32 = 13) (hg : g < 2) :
    Site w f t ⟨i+1,1+w.extra i,241+13*g⟩ (.wait (208+8*g) (i+1)) ∧
    Site w f t ⟨i+1,1+w.extra i,264+3*g⟩ (.arrive (224+8*g) i (t.2.val%32)) := by
  rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
    refine ⟨tailSite home hi ?_ ?_,tailSite home hi ?_ ?_⟩ <;>
    simp [tail,warp,catalog,relative,base] <;> omega

end Lachesis.FA4Clc.Proof.Routing
