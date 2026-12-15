import Proofs.FA4.Staging.Unique

/-!
# The half-tile handshake between correction and epilogue

All correction lanes send their vector writes to the epilogue warp. All members of that warp release the half tile after a group-read wait. For the first half the second commit is newer, so wait_group.read 1 suffices.
-/

namespace Lachesis.FA4.Staging

open Lachesis.Front
open Protocol (Label)
open Lachesis.FA4.Matrix (Execution)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {e x j : E} {i g u k r : Nat}

namespace Epilogue

variable {i' : Nat}

def ready (ℓ : KLaunch) (i g : Nat) : Point := ⟨i+1,keys ℓ,4390+360*g⟩
def acquire (i g : Nat) : Point := ⟨i+1,0,197+13*g⟩
def release (i g : Nat) : Point := ⟨i+1,0,220+3*g⟩
def reuse (ℓ : KLaunch) (i g : Nat) : Point := ⟨i+1,keys ℓ,4039+360*g⟩

theorem correction (hi : i < passes ℓ t.1) (hg : g < 2) (ht : t.2.val/128 = 2) :
    Label f t (ready ℓ i g) (.arrive (208+8*g) i (t.2.val%128)) ∧
    Label f t (reuse ℓ i g) (.wait (224+8*g) i) := by
  have label (pc : Nat) (s : Site) (hp : 4019 ≤ pc)
      (ha : Site.correction (keys ℓ) i (keys ℓ) t.2 pc = some s) :
      Label f t ⟨i+1,keys ℓ,pc⟩ s := by
    have h : i+1 ≤ passes ℓ t.1 := hi
    have hs : Site.stage (keys ℓ) (keys ℓ) pc 3562 4019 := by unfold Site.stage; split_ifs <;> omega
    simp only [Protocol.Label,siteAt,h,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,Site.tile,
      show ¬t.2.val < 256 by omega,show t.2.val < 384 by omega,hs,ha]
  exact ⟨label _ _ (by omega) (by rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> rfl),
    label _ _ (by omega) (by rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> rfl)⟩

theorem labels (hi : i < passes ℓ t.1) (hg : g < 2) (ht : t.2.val/32 = 13) :
    Label f t (acquire i g) (.wait (208+8*g) (i+1)) ∧
    Label f t (release i g) (.arrive (224+8*g) i (t.2.val%32)) := by
  have h : i+1 ≤ passes ℓ t.1 := hi
  simp only [Protocol.Label,siteAt,acquire,release,h,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,
    Site.tile,show ¬t.2.val < 256 by omega,show ¬t.2.val < 384 by omega,
    show ¬t.2.val < 416 by omega,show t.2.val < 448 by omega]
  rcases (show g = 0 ∨ g = 1 by omega) with rfl|rfl <;> exact ⟨rfl,rfl⟩

theorem vector (ℓ : KLaunch) (i g : Nat) (hr : r < 16) :
    reuse ℓ i g < (Op.vector g r).point i (keys ℓ) ∧
    (Op.vector g r).point i (keys ℓ) < (Op.proxy false g).point i (keys ℓ) ∧
    (Op.proxy false g).point i (keys ℓ) < ready ℓ i g := by
  refine ⟨.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩⟩
  all_goals simp only [reuse,ready,Op.point,Op.pc]; (try split_ifs) <;> omega

theorem store (i u : Nat) (hg : g < 2) :
    acquire i g < (Op.store g u).point i 0 ∧
    (Op.store g u).point i 0 < (Op.commit g).point i 0 ∧
    (Op.commit g).point i 0 < (Op.wait g).point i 0 ∧
    (Op.wait g).point i 0 < (Op.proxy true g).point i 0 ∧
    (Op.proxy true g).point i 0 < release i g := by
  refine ⟨.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,
    .inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩⟩
  all_goals simp only [acquire,release,Op.point,Op.pc]; (try split_ifs) <;> omega

theorem publish (H : Execution d f G) (h : Drain f G t i g u j e)
    (ht : t'.2.val/128 = 2) (hc : t'.1 = t.1) (hi : i' ≤ i) :
    Matrix.Link f G t' (ready ℓ i' g) t (acquire i g) := by
  have ha := (correction (f := f) (i := i') (by rw [hc]; exact Nat.lt_of_le_of_lt hi h.tile) h.half ht).1
  have hw := (labels (f := f) h.tile h.half h.warp).1
  have hr := prior_reached (H.labels.prior hw.role) h.payload.point.reached (store i u h.half).1
  exact H.arrive ha hw hr hc (Nat.lt_succ_of_le hi)

theorem returned (H : Execution d f G) (h : Drain f G t i g u j e)
    (h' : Write f G t' i' g r k x) (hc : t.1 = t'.1) (hi : i < i') :
    Matrix.Link f G t (release i g) t' (reuse ℓ i' g) := by
  have ha := (labels (f := f) h.tile h.half h.warp).2
  have hw := (correction (f := f) h'.tile h'.half h'.lane).2
  have hr := prior_reached (H.labels.prior hw.role) h'.point.reached (vector ℓ i' g h'.vector).1
  exact H.arrive ha hw hr hc hi

end Epilogue
end Lachesis.FA4.Staging
