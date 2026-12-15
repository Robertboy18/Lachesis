import Proofs.FA4.Protocol.Reuse
import Proofs.FA4.Protocol.Pending

/-!
# A required phase cannot be skipped

For each parity wait, identify the lane or elected contributor held at
that wait, directly or by a return path from a different word. At the
drain the next phase may have no contributor.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Site

variable {n k i j pc t b m : Nat} {wins : Bool} {p : Point}

private theorem protect_loader (hk : 0 < k) (ht : t/32 = 14) (hi : i < n)
    (hj : stage k j pc 428 509) (hl : loader k i j wins pc = some (.wait b m)) :
    Protected n k t ⟨i+1,j,pc⟩ (.mb b) m := by
  simp only [loader] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [stage] at hj
  all_goals first
    | apply protect_copy; apply guards_loader ht (by omega) (by omega); split_ifs <;> omega
    | apply protect_release hk; apply guards_loader ht (by omega) (by omega); split_ifs <;> omega
    | apply protect_q_commit (b := 0) (.inl rfl) hk
    | apply protect_q_commit (b := 8) (.inr rfl) hk
    | apply Protected.direct
  all_goals simp [slot,hi.ne,Guards,ht]
  all_goals change Point.Lt _ _; simp [Point.Lt,hj]

private theorem protect_mma (hk : 0 < k) (ht : t/32 = 12) (hj : stage k j pc 753 989)
    (hl : mma k i j wins pc = some (.wait b m)) (hb : b < 80 ∨ 208 ≤ b) :
    Protected n k t ⟨i+1,j,pc⟩ (.mb b) m := by
  simp only [mma] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [stage] at hj
  all_goals first
    | omega
    | apply protect_consumer hk; apply guards_key ht (by omega); split <;> omega
    | apply protect_consumer hk; apply guards_value ht (by omega); split <;> omega
    | apply protect_q_consumer (.inl rfl) hk
    | apply protect_q_consumer (.inr rfl) hk
  all_goals simp [slot,Guards,ht]; exact .inr ⟨rfl,.inl (by dsimp; omega)⟩

private theorem protect_tail (hk : 0 < k) (hl : drain n k t wins pc = some (.wait b m))
    (hb : b < 80 ∨ 208 ≤ b) : Protected n k t ⟨n+1,0,pc⟩ (.mb b) m := by
  simp only [drain] at hl
  split at hl <;> first | contradiction | split at hl <;> cases hl
  all_goals first
    | omega
    | apply protect_drain hk; omega
    | exact protect_q_drain hk _ _ _
    | exact protect_output_drain hk _ _ _

private theorem protect_output (hk : 0 < k) (ht : t/128 = 2) (hj : stage k j pc 3562 4019)
    (hl : correction k i j t pc = some (.wait b m)) (hb : b < 80 ∨ 208 ≤ b) :
    Protected n k t ⟨i+1,j,pc⟩ (.mb b) m := by
  simp only [correction] at hl
  split at hl <;> cases hl
  all_goals simp [stage] at hj
  all_goals first
    | omega
    | apply protect_corr (b := 208) (.inl rfl) hk
    | apply protect_corr (b := 216) (.inr rfl) hk
  all_goals simp [slot,Guards]; exact ⟨by omega,.inr ⟨rfl,.inr ⟨hj,by simp⟩⟩⟩

private theorem protect_epilogue (hk : 0 < k) (ht : t/32 = 13)
    (hl : epilogue i t pc = some (.wait b m)) : Protected n k t ⟨i+1,0,pc⟩ (.mb b) m := by
  simp only [epilogue] at hl
  split at hl <;> cases hl
  all_goals first | apply protect_epi (.inl rfl) hk | apply protect_epi (.inr rfl) hk
  all_goals simp [slot,Guards]; exact ⟨by omega,.inr ⟨rfl,.inr ⟨rfl,by simp⟩⟩⟩

theorem protects (hk : 0 < k) (ht : t < 512) (hl : siteAt n k t wins p = some (.wait b m)) :
    Protected n k t p (.mb b) m := by
  by_cases h : 80 ≤ b ∧ b < 160
  · exact (score_chains hk ht hl h).2 rfl
  by_cases h' : 160 ≤ b ∧ b < 208
  · exact (correction_chains hk ht hl).2.2 h' rfl
  have hb : b < 80 ∨ 208 ≤ b := by omega
  obtain ⟨_|i,j,pc⟩ := p
  · simp only [siteAt,ite_true] at hl
    split at hl <;> try contradiction
    simp only [entry] at hl
    split at hl <;> first | contradiction | split at hl <;> cases hl
  simp only [siteAt,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] at hl
  split at hl
  · simp only [tile] at hl
    split_ifs at hl <;> first
      | exact protect_loader hk (by omega) (by omega) (by assumption) hl
      | exact protect_mma hk (by omega) (by assumption) hl hb
      | exact protect_output hk (by omega) (by assumption) hl hb
      | subst j; exact protect_epilogue hk (by omega) hl
      | simp only [softmax] at hl
    split at hl <;> first | (split at hl <;> cases hl) | cases hl
    all_goals omega
  split at hl <;> try contradiction
  rename_i he
  obtain ⟨he,rfl⟩ := he
  cases he
  exact protect_tail hk hl hb

end Lachesis.FA4.Protocol
