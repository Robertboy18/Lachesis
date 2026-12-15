import Proofs.FA4.Protocol.Inspect

/-! # Every synchronization site belongs to its checked interval -/

namespace Lachesis.FA4.Protocol

open Site
open Cut (Slice Frame Stage period)

variable {n k t i j pc : Nat} {w : Bool} {s : Slice} {a : Frame} {z : Site} {p : Point}

private theorem candidates_site (h : siteAt n k t w p = some z) : p.pc ∈ candidates := by
  rcases p with ⟨i,j,pc⟩
  change pc ∈ candidates
  apply List.mem_filter.mpr
  simp only [siteAt,tile] at h
  split_ifs at h <;> first
    | simp only [entry] at h
    | simp only [loader] at h
    | simp only [mma] at h
    | simp only [softmax] at h
    | simp only [correction] at h
    | simp only [epilogue] at h
    | simp only [drain] at h
  all_goals split at h <;> first | contradiction | exact ⟨List.mem_range.mpr (by decide),rfl⟩

private theorem valid_site (h : siteAt n k t w p = some z) :
    Slice.Valid n k t ⟨p.outer,p.inner⟩ := by
  simp only [Slice.Valid,Cut.multi,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  simp only [siteAt,tile] at h
  split_ifs at h <;> try omega
  all_goals rename_i hst
  all_goals simp only [stage] at hst; split_ifs at hst <;> omega

theorem demanded {a : Act} (h : roleAt n k t w p = some a) :
    Slice.Valid n k t ⟨p.outer,p.inner⟩ ∧ p.pc ∈ candidates := by
  obtain ⟨z,h,_⟩ := Option.map_eq_some_iff.mp h
  exact ⟨valid_site h,candidates_site h⟩

end Lachesis.FA4.Protocol
