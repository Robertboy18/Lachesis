import Proofs.FA4.Protocol.Query
import Proofs.FA4.Protocol.Epilogue
import Proofs.FA4.Protocol.Score
import Proofs.FA4.Protocol.Correction
import Proofs.FA4.Protocol.Rules

/-! # Return paths to every reused barrier word -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front Site

variable {n k t m j b id : Nat} {wins : Bool} {p : Point} {s : Site} {w : Word}

private theorem low_bar (hl : siteAt n k t wins p = some s) (hs : s.sends = some (.bar id,m+1,j))
    (hb : id < 3) : id = 2 ∧ m = 0 ∧ j < 416 := by
  cases s <;> simp [Site.sends] at hs
  obtain ⟨rfl,rfl,rfl⟩ := hs
  simp only [siteAt,tile] at hl
  split_ifs at hl <;> first
    | simp only [entry] at hl
    | simp only [loader] at hl
    | simp only [mma] at hl
    | simp only [softmax] at hl
    | simp only [correction] at hl
    | simp only [epilogue] at hl
    | simp only [drain] at hl
  all_goals split at hl <;> first | (split at hl <;> cases hl) | cases hl | simp at hl
  all_goals omega

private theorem bar_two (hj : j < 416) : Reuse n k (.bar 2) 1 j := by
  apply Chain.here
  simp [slot,namedSlot]
  rintro u win p ⟨rfl,rfl⟩
  by_cases h : u < 256
  · exact ⟨⟨0,0,1114⟩,.bar 2 416 true 0 u,.inl (by simp),by simp [siteAt,entry,h],rfl⟩
  by_cases h' : u < 384
  · exact ⟨⟨0,0,3461⟩,.bar 2 416 true 0 u,.inl (by simp),by simp [siteAt,entry,show u/128 = 2 by omega],rfl⟩
  exact ⟨⟨0,0,558⟩,.bar 2 416 true 0 u,.inl (by simp),by simp [siteAt,entry,show u/32 = 12 by omega],rfl⟩

private theorem ring_index (m : Nat) (hv : (Word.mb b).Valid) (hb : j ≤ b ∧ b < j + 24)
    (hj : j = 32 ∨ j = 56) : ∃ r, b = ring j r ∧ m = r/3 := by
  change b % 8 = 0 ∧ b < 240 at hv
  refine ⟨3*m+(b-j)/8,?_⟩
  unfold ring
  omega

theorem reuses (hk : 0 < k) (ht : t < 512) (hl : siteAt n k t wins p = some s)
    (hs : s.sends = some (w,m+1,j)) : Reuse n k w (m+1) j := by
  have hv := (Site.shape hl).1
  obtain ⟨hw,hj⟩ := Site.send_shape (Site.shape hl) hs
  rw [hw] at hv
  have ha := realized hk hl hs
  cases w with
  | bar id =>
    by_cases hb : 3 ≤ id
    · exact (correction_chains hk ht hl).1 hb hs
    obtain ⟨rfl,rfl,hj⟩ := low_bar hl hs (by omega)
    exact bar_two hj
  | mb b =>
    have hvalid : b%8 = 0 ∧ b < 240 := hv
    by_cases h32 : b < 32
    · have h : b = 0 ∨ b = 8 ∨ b = 16 ∨ b = 24 := by omega
      rcases h with rfl|rfl|rfl|rfl
      · exact reuse_q (.inl rfl) hk ha
      · exact reuse_q (.inr rfl) hk ha
      · exact reuse_q_commit (b := 0) (.inl rfl) hk ha
      · exact reuse_q_commit (b := 8) (.inr rfl) hk ha
    by_cases h56 : b < 56
    · obtain ⟨r,rfl,he⟩ := ring_index (m+1) hv (j := 32) (by omega) (.inl rfl)
      rw [he] at ha ⊢
      exact reuse_copy hk ha
    by_cases h80 : b < 80
    · have h : b = 56 ∨ b = 64 ∨ b = 72 := by omega
      have hj' : j < 1 := by rcases h with rfl|rfl|rfl <;> exact hj
      obtain ⟨r,rfl,he⟩ := ring_index (m+1) hv (j := 56) (by omega) (.inr rfl)
      rw [he,show j = 0 by omega] at ha ⊢
      exact reuse_release hk ha
    by_cases h160 : b < 160
    · exact (score_chains hk ht hl (b := b) (by omega)).1 hs
    by_cases h208 : b < 208
    · exact (correction_chains hk ht hl).2.1 (show 160 ≤ b ∧ b < 208 by omega) hs
    have h : b = 208 ∨ b = 216 ∨ b = 224 ∨ b = 232 := by omega
    rcases h with rfl|rfl|rfl|rfl
    · exact reuse_output (.inl rfl) hj ha
    · exact reuse_output (.inr rfl) hj ha
    · exact reuse_free (b := 208) (.inl rfl) hj ha
    · exact reuse_free (b := 216) (.inr rfl) hj ha

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {a x : E} {l : Loc}

theorem Context.checked (h : Context d f G) (hm : Matrix.Trace d f) : (All f G).Rules G := by
  apply h.all_rules hm
  intro t p s w m j hl hs
  exact reuses (keys_range ℓ).1 (by rw [← h.block]; exact t.2.isLt) hl hs

theorem Context.flow (h : Context d f G) (hm : Matrix.Trace d f) (hx : (ℓ.prog d).Executes runs G) :
    Flow f G := h.flow_of hx (h.checked hm)

theorem Context.defined (h : Context d f G) (hm : Matrix.Trace d f) (ha : G.In a l) (hl : ¬OffWord l) :
    ∀ x ∈ G.acc? a, x.2.defined := h.defined_of hm (h.checked hm) ha hl

theorem Context.phases (h : Context d f G) (hm : Matrix.Trace d f) : ¬G.UnwaitedPhase :=
  h.phases_of (h.checked hm)

end Lachesis.FA4.Protocol
