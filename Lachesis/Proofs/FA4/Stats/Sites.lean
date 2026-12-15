import Proofs.FA4.Stats.Trace
import Proofs.FA4.Protocol.Trace

/-!
# Statistics exchanges at protocol sites

The named 64-lane barrier sends each word to the corresponding correction
lane. The return via mbarrier is per group of 128 rows. Group 1 returns
the word at the next iteration except in the tail.
-/

namespace Lachesis.FA4.Stats.Cell.Uses

open Lachesis.Front
open Protocol (Label)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {t : Thread ℓ} {b : Cell ℓ}
  (f : Profile ℓ runs)

private theorem soft (h : b.Uses t true) {j pc : Nat} {s : Site}
    (hj : Site.stage (keys ℓ) j pc 2531 3449)
    (hs : Site.softmax (keys ℓ) b.i j b.row (f.wins t) pc = some s) :
    Label f t ⟨b.i+1,j,pc⟩ s := by
  have ht : t.2.val = b.row := h.2
  simp [Label,siteAt,h.1,Site.tile,ht,b.bound,hj,hs]

private theorem corr (h : b.Uses t false) {j pc : Nat} {s : Site}
    (hj : Site.stage (keys ℓ) j pc 3562 4019)
    (hs : Site.correction (keys ℓ) b.i j t.2.val pc = some s) :
    Label f t ⟨b.i+1,j,pc⟩ s := by
  have ht : t.2.val = 256+b.row%128 := h.2
  simp [Label,siteAt,h.1,Site.tile,show ¬t.2.val < 256 by omega,show t.2.val < 384 by omega,hj,hs]

@[local simp] private theorem by_pc {o j p q : Nat} :
    (⟨o,j,p⟩ : Point) < ⟨o,j,q⟩ ↔ p < q := by
  change Point.Lt _ _ ↔ _
  simp [Point.Lt]

theorem send (h : b.Uses t true) :
    ∃ p, b.point true < p ∧ Label f t p (.bar (3+b.row/32) 64 false b.phase (b.row%32)) := by
  rcases b.end_le.lt_or_eq with hj | hj
  · refine ⟨⟨b.i+1,b.j,2742⟩,?_,soft f h ⟨b.pos,hj⟩ rfl⟩
    simp [point,request,Request.pc,hj.ne]
  refine ⟨⟨b.i+1,b.j,3451⟩,?_,soft f h hj rfl⟩
  cases he : b.extra <;> simp [point,request,Request.pc,hj,he]

theorem receive (h : b.Uses t false) :
    ∃ p, p < b.point false ∧ Label f t p (.bar (3+b.row/32) 64 true b.phase (32+t.2.val%32)) := by
  have ht : t.2.val = 256+b.row%128 := h.2
  have hb := b.bound
  rcases (show b.row/128 = 0 ∨ b.row/128 = 1 by omega) with hg | hg
  · have hw : 3+t.2.val/32%4 = 3+b.row/32 := by omega
    rcases b.end_le.lt_or_eq with hj | hj
    · refine ⟨⟨b.i+1,b.j,3562⟩,?_,corr f h ⟨b.pos,hj⟩ (by rw [← hw]; rfl)⟩
      simp [point,request,Request.pc,hj.ne,hg]
    refine ⟨⟨b.i+1,b.j,4031⟩,?_,corr f h hj (by rw [← hw]; rfl)⟩
    simp [point,request,Request.pc,hj,hg]; omega
  have hw : 7+t.2.val/32%4 = 3+b.row/32 := by omega
  rcases b.end_le.lt_or_eq with hj | hj
  · refine ⟨⟨b.i+1,b.j,3787⟩,?_,corr f h ⟨b.pos,hj⟩ (by rw [← hw]; rfl)⟩
    simp [point,request,Request.pc,hj.ne,hg]
  refine ⟨⟨b.i+1,b.j,4391⟩,?_,corr f h hj (by rw [← hw]; rfl)⟩
  simp [point,request,Request.pc,hj,hg]; omega

theorem retire (h : b.Uses t false) :
    ∃ p, b.point false < p ∧ Label f t p (.arrive (192+8*(b.row/128)) b.phase (t.2.val%128)) := by
  have hb := b.bound
  rcases (show b.row/128 = 0 ∨ b.row/128 = 1 by omega) with hg | hg
  · rw [hg]
    rcases b.end_le.lt_or_eq with hj | hj
    · refine ⟨⟨b.i+1,b.j,4015⟩,?_,corr f h ⟨b.pos,hj⟩ rfl⟩
      simp [point,request,Request.pc,hj.ne,hg]
    refine ⟨⟨b.i+1,b.j,4034⟩,?_,corr f h hj rfl⟩
    cases he : b.extra <;> simp [point,request,Request.pc,hj,hg,he]
  rw [hg]
  rcases b.end_le.lt_or_eq with hj | hj
  · rcases Nat.lt_or_eq_of_le hj with hj' | hj'
    · refine ⟨⟨b.i+1,b.j+1,3786⟩,.inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩,
        corr f h ⟨Nat.succ_pos _,hj'⟩ ?_⟩
      simp [Site.correction,phase,← Nat.add_assoc]
    refine ⟨⟨b.i+1,b.j+1,4030⟩,.inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩,corr f h hj' ?_⟩
    simp [Site.correction,phase,← Nat.add_assoc]
  refine ⟨⟨b.i+1,b.j,4394⟩,?_,corr f h hj rfl⟩
  cases he : b.extra <;> simp [point,request,Request.pc,hj,hg,he]

theorem reuse (h : b.Uses t true) :
    ∃ p, p < b.point true ∧ Label f t p (.wait (192+8*(b.row/128)) b.phase) := by
  have hp := b.pos
  have hj := b.end_le
  have he : b.phase = b.i*(keys ℓ+1)+(b.j-1)+1 := by unfold phase; omega
  rw [he]
  by_cases hz : b.j = 1
  · exact ⟨⟨b.i+1,b.j-1,2397⟩,.inr ⟨rfl,.inl (by simp [point,hz])⟩,
      soft f h (show b.j-1 = 0 by omega) rfl⟩
  exact ⟨⟨b.i+1,b.j-1,3309⟩,.inr ⟨rfl,.inl (by dsimp [point]; omega)⟩,
    soft f h ⟨by omega,by omega⟩ rfl⟩

end Lachesis.FA4.Stats.Cell.Uses
