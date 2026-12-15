import Proofs.FA4.Protocol.Words

/-! # Verifying the mode of every labelled instruction -/

namespace Lachesis.FA4

open Lachesis.Front

namespace Site

variable {n k i j t pc : Nat} {wins : Bool} {s : Site}

private theorem entry_shape (h : entry t wins pc = some s) : s.Shape := by
  simp only [entry] at h
  split at h <;> first | contradiction | (split at h <;> cases h)
  all_goals simp [Shape,word,Word.Valid,Word.mode,Word.count]
  all_goals omega

private theorem drain_shape (h : drain n k t wins pc = some s) : s.Shape := by
  simp only [drain] at h
  split at h <;> first | contradiction | (split at h <;> cases h)
  all_goals simp [Shape,word,Word.Valid,Word.mode,ring]
  all_goals omega

private theorem loader_shape (h : loader k i j wins pc = some s) : s.Shape := by
  simp only [loader] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals simp [Shape,word,Word.Valid,Word.mode,ring]
  all_goals omega

private theorem commit_ring (r m : Nat) : Shape (.commit (ring 56 r) m) := by
  have : r%3 = 0 ∨ r%3 = 1 ∨ r%3 = 2 := by omega
  rcases this with h | h | h <;> simp [Shape,word,Word.Valid,ring,h,Word.mode,Word.count]

private theorem mma_shape (h : mma k i j wins pc = some s) : s.Shape := by
  simp only [mma] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals first | exact commit_ring _ _ | simp [Shape,word,Word.Valid,Word.mode,ring,Word.count]
  all_goals omega

private theorem softmax_shape (ht : t < 256) (h : softmax k i j t wins pc = some s) : s.Shape := by
  simp only [softmax] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals simp [Shape,word,Word.Valid,Word.mode,Word.count]
  all_goals first | omega | split_ifs <;> (try simp) <;> omega

private theorem correction_shape (h : correction k i j t pc = some s) : s.Shape := by
  simp only [correction] at h
  split at h <;> cases h
  all_goals simp [Shape,word,Word.Valid,Word.mode,Word.count]
  all_goals omega

private theorem epilogue_shape (h : epilogue i t pc = some s) : s.Shape := by
  simp only [epilogue] at h
  split at h <;> cases h
  all_goals simp [Shape,word,Word.Valid,Word.mode,Word.count]
  all_goals omega

theorem shape {p : Point} (h : siteAt n k t wins p = some s) : s.Shape := by
  simp only [siteAt,tile] at h
  split_ifs at h <;> first
    | exact entry_shape h
    | exact drain_shape h
    | exact loader_shape h
    | exact mma_shape h
    | exact softmax_shape (by assumption) h
    | exact correction_shape h
    | exact epilogue_shape h

end Site

theorem Protocol.Label.shape {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)}
    {f : Profile ℓ runs} {t : Thread ℓ} {p : Point} {s : Site} (h : Protocol.Label f t p s) :
    s.Shape := Site.shape h

end Lachesis.FA4
