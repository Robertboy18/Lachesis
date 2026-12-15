import Proofs.FA4Clc.Routing.Visits

/-!
# Publishing and consuming the scalar statistics

There is no scalar transfer in the peel. The first iteration after the
peel and the final row statistics use the same pair of barriers. Both
correction groups retire each row in the same iteration that reads it.
-/

namespace Lachesis.FA4Clc.Proof.Routing

open Front
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {w : Work ℓ} {t : Thread ℓ} {i z g : Nat}

theorem statistic_write (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (soft : t.2.val < 256) :
    let phase := w.keyStart i + (z+1) + i
    let send := if z+1 = 1+w.extra i then 5211 else if z+1 ≤ w.masks i then 3469 else 4486
    let reuse := if z = 0 then 2697 else if z ≤ w.masks i then 4110 else 5063
    Site w f t ⟨i+1,z+1,send⟩ (.bar (3+t.2.val/32) 64 false phase (t.2.val%32)) ∧
    Site w f t ⟨i+1,z,reuse⟩ (.wait (192+8*(t.2.val/128)) phase) := by
  intro phase send reuse
  have lo : t.2.val/32 < 8 := by omega
  have half : t.2.val/32/4 = t.2.val/128 := by omega
  refine ⟨followingSite home hi hz ?_ ?_,keySite home hi hz ?_ ?_⟩
  · by_cases last : z+1 = 1+w.extra i <;> by_cases m : z+1 ≤ w.masks i <;>
      simp [last,m,send,tail,repeatKey,lo]
  · by_cases last : z+1 = 1+w.extra i <;> by_cases m : z+1 ≤ w.masks i <;>
      simp [last,m,send,catalog,relative,base,phase,show ¬3+t.2.val/32 < 3 by omega] <;> omega
  · by_cases head : z = 0 <;> by_cases m : z ≤ w.masks i <;>
      simp [head,m,reuse,peel,repeatKey,lo]
  rcases (show t.2.val/128 = 0 ∨ t.2.val/128 = 1 by omega) with hg | hg <;>
    by_cases head : z = 0 <;> by_cases m : z ≤ w.masks i <;>
    simp [head,m,reuse,catalog,relative,base,phase,half,hg] <;> omega

theorem statistic_read (home : t.1 = w.home) (hi : i ≤ w.stream.extra) (hz : z ≤ w.extra i)
    (group : t.2.val/128 = 2) (hg : g < 2) :
    let phase := w.keyStart i + (z+1) + i
    let receive := if z+1 = 1+w.extra i then 5864+353*g else 5400+230*g
    let retire := if z+1 = 1+w.extra i then 5868+352*g else 5403+229*g
    Site w f t ⟨i+1,z+1,receive⟩ (.bar (3+4*g+t.2.val/32%4) 64 true phase (32+t.2.val%32)) ∧
    Site w f t ⟨i+1,z+1,retire⟩ (.arrive (192+8*g) phase (t.2.val%128)) := by
  intro phase receive retire
  have lo : ¬t.2.val/32 < 8 := by omega
  have high : t.2.val/32 < 12 := by omega
  rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;>
    refine ⟨followingSite home hi hz ?_ ?_,followingSite home hi hz ?_ ?_⟩ <;>
    by_cases last : z+1 = 1+w.extra i <;>
    simp [last,receive,retire,phase,tail,repeatKey,lo,high,catalog,relative,base,
      show ¬3+t.2.val/32%4 < 3 by omega,show ¬7+t.2.val/32%4 < 3 by omega] <;> omega

end Lachesis.FA4Clc.Proof.Routing
