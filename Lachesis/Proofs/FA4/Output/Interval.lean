import Proofs.FA4.Flow.Reply
import Proofs.Kit.Value.Registers.Path

/-! # Intervals inside one profile row -/

namespace Lachesis.FA4.Profile

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {u : Thread ℓ} {x : ThreadTape d runs u}
  {i j k a z lo hi : Nat}

theorem adjacent (hi : i < (runs u).length) (hj : j < (runs u).length)
    (hpos : f.pos u i = ⟨a,z,lo⟩) (hpos' : f.pos u j = ⟨a,z,lo+1⟩) :
    i+1 = j := by
  have hlt : i < j := by
    apply (f.lt hi hj).mp
    rw [hpos,hpos']
    exact .inr ⟨rfl,.inr ⟨rfl,Nat.lt_succ_self _⟩⟩
  by_contra! hn
  have h₁ := f.mono (show i+1 < (runs u).length by omega) (Nat.lt_succ_self i)
  have h₂ := f.mono hj (show i+1 < j by omega)
  rw [hpos] at h₁
  rw [hpos'] at h₂
  change Point.Lt _ _ at h₁ h₂
  simp only [Point.Lt] at h₁ h₂
  omega

theorem between (loc : ∀ {s}, s < (runs u).length → (x.st s).pc = (f.pos u s).pc)
    (hj : j < (runs u).length) (h₀ : f.pos u i = ⟨a,z,lo⟩)
    (h₁ : f.pos u j = ⟨a,z,hi⟩) (hl : i ≤ k) (hu : k ≤ j) :
    f.pos u k = ⟨a,z,(x.st k).pc⟩ := by
  rw [loc (lt_of_le_of_lt hu hj)]
  rcases hl.eq_or_lt with rfl | hl
  · rw [h₀]
  rcases hu.eq_or_lt with rfl | hu
  · rw [h₁]
  have left := f.mono (lt_trans hu hj) hl
  have right := f.mono hj hu
  rw [h₀] at left
  rw [h₁] at right
  change Point.Lt _ _ at left right
  generalize f.pos u k = p at *
  cases p
  simp only [Point.Lt,Point.mk.injEq,and_true] at left right ⊢
  omega

theorem keeps (loc : ∀ {s}, s < (runs u).length → (x.st s).pc = (f.pos u s).pc)
    (hi' : i < (runs u).length) (hj : j < (runs u).length) (h₀ : f.pos u i = ⟨a,z,lo⟩)
    (h₁ : f.pos u j = ⟨a,z,hi⟩) (order : lo ≤ hi)
    {ds : List Nat} (check : Tape.untouched d.body lo hi ds) :
    ∀ r ∈ ds, (x.st j).regs r = (x.st i).regs r := by
  apply x.keeps check _ hj
  · intro k hk hk'
    rw [loc (lt_trans hk' hj)]
    have h₂ := f.mono hj hk'
    rw [h₁] at h₂
    rcases hk.eq_or_lt with rfl|lt
    · rw [h₀] at h₂ ⊢
      change Point.Lt _ _ at h₂
      simp only [Point.Lt] at h₂ ⊢
      omega
    have h₃ := f.mono (lt_trans hk' hj) lt
    rw [h₀] at h₃
    change Point.Lt _ _ at h₃ h₂
    simp only [Point.Lt] at h₃ h₂
    omega
  by_contra! h
  have e := f.mono hi' h
  rw [h₀,h₁] at e
  change Point.Lt _ _ at e
  simp only [Point.Lt] at e
  omega

end Lachesis.FA4.Profile
