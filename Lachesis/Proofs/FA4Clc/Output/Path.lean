import Proofs.FA4Clc.Output.Verified

/-!
# Both choices write a vector

Fix a vector in the half-tile. If it has not been written, every
successor stays in the part of the path before its store. This set
includes the jump into the zero arm. It excludes the proxy fence.
-/

namespace Lachesis.FA4Clc.Proof.Output

open Front Flow
open FA4 (Point Profile Thread prior_reached)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ}
  {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {g r i k : Nat}

private theorem step (h : path d.body g r) (hit : k+1 < (runs t).length)
    (before : pending g r ((tape t).st k).pc) (skip : ¬crosses g r ((tape t).st k).pc) :
    pending g r ((tape t).st (k+1)).pc := by
  obtain ⟨_,a,o,line,facts⟩ := Warp.stepFacts
    ((tape t).step (List.getElem?_eq_getElem (show k < (runs t).length by omega)))
  have ok := List.all_eq_true.mp h _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  have no : crosses g r ((tape t).st k).pc = false := Bool.eq_false_iff.mpr skip
  simp only [before,no,Bool.not_true,Bool.false_or] at ok
  rcases Warp.nextPc_mem (facts.pc ((tape t).fault_free hit)) with next | last
  · exact List.all_eq_true.mp ok _ next
  obtain ⟨_,_,_,line',_⟩ := Warp.stepFacts ((tape t).step (List.getElem?_eq_getElem hit))
  exact (Nat.ne_of_lt (List.getElem?_eq_some_iff.mp line').1 last).elim

private theorem between {m n a b : Nat} (hm : m < (runs t).length)
    (hn : n < (runs t).length) (pm : f.pos t m = tail w i a) (pn : f.pos t n = tail w i b)
    (lo : m ≤ k) (hi : k ≤ n) : f.pos t k = tail w i (f.pos t k).pc := by
  have left : ¬Point.Lt (f.pos t k) (tail w i a) := by
    rw [← pm]
    exact fun lt => (Nat.not_lt_of_ge lo) ((f.lt (hi.trans_lt hn) hm).mp lt)
  have right : ¬Point.Lt (tail w i b) (f.pos t k) := by
    rw [← pn]
    exact fun lt => (Nat.not_lt_of_ge hi) ((f.lt hn (hi.trans_lt hn)).mp lt)
  generalize f.pos t k = p at left right ⊢
  cases p
  simp only [Point.Lt,tail,Point.mk.injEq,and_true] at left right ⊢
  omega

theorem Context.vector_visit (H : Context w f tape G)
    (home : t.1 = w.home) (corr : t.2.val/128 = 2) (hi : i ≤ w.stream.extra)
    (hg : g < 2) (hr : r < 16) (done : f.reached t (tail w i (6212+354*g))) :
    ∃ z, f.reached t (tail w i (vectorPC g r z)) := by
  have site := (Routing.correction (f := f) home hi corr hg).2
  obtain ⟨n,hn,pn⟩ := done
  obtain ⟨m,lt,pm⟩ := (H.chart.prior site).prior hn (by
    rw [pn]; exact .inr ⟨rfl,.inr ⟨rfl,by change 5873+352*g < 6212+354*g; omega⟩⟩)
  have hm := lt.trans hn
  have h₁ := vector_bounds hg hr false
  have h₂ := vector_bounds hg hr true
  by_contra never
  have keep (k : Nat) (lo : m ≤ k) (upper : k ≤ n) : pending g r ((tape t).st k).pc := by
    induction k,lo using Nat.le_induction with
    | base =>
      rw [← H.run.matrix.pc home hm,pm]
      simp only [pending,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
      exact ⟨le_rfl,.inl h₁.1.le⟩
    | succ k lo ih =>
      apply step (all_paths H.code hg hr) (upper.trans_lt hn) (ih (by omega))
      intro cross
      have small : k < (runs t).length := by omega
      have loc := between hm hn pm pn lo (by omega : k ≤ n)
      rw [← H.run.matrix.pc home small] at cross
      simp only [crosses,Bool.or_eq_true,beq_iff_eq] at cross
      rcases cross with eq | eq
      · exact never ⟨false,k,small,loc.trans (congrArg (tail w i) eq)⟩
      · exact never ⟨true,k,small,loc.trans (congrArg (tail w i) eq)⟩
  have bad := keep n lt.le le_rfl
  rw [← H.run.matrix.pc home hn,pn] at bad
  simp only [pending,tail,Bool.and_eq_true,Bool.or_eq_true] at bad
  rcases bad.2 with le | ⟨_,le⟩
  · exact (Nat.not_le_of_lt h₁.2) (of_decide_eq_true le)
  exact (Nat.not_le_of_lt h₂.2) (of_decide_eq_true le)

end Lachesis.FA4Clc.Proof.Output
