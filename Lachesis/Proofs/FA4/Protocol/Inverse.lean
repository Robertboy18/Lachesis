import Proofs.FA4.Protocol.Slot

/-! # Every labelled contributor occupies its claimed slot -/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

variable {n k i j t pc : Nat} {wins : Bool} {p : Point} {s : Site}

theorem copy_slot (n k r seat : Nat) :
    slot n k (.mb (Site.ring 32 r)) (r/3) seat = copySlot k r seat := by
  have hr : 32 ≤ Site.ring 32 r ∧ Site.ring 32 r < 56 ∧ (Site.ring 32 r-32)/8 = r%3 := by unfold Site.ring; omega
  simp [slot,show Site.ring 32 r ≠ 0 by omega,
    show Site.ring 32 r ≠ 8 by omega,
    show ¬Site.ring 32 r < 32 by omega,
    show Site.ring 32 r < 56 by omega,
    show 3*(r/3)+(Site.ring 32 r-32)/8 = r by omega]

theorem release_slot (n k r : Nat) :
    slot n k (.mb (Site.ring 56 r)) (r/3) 0 = releaseSlot k r := by
  have hr : 56 ≤ Site.ring 56 r ∧ Site.ring 56 r < 80 ∧ (Site.ring 56 r-56)/8 = r%3 := by unfold Site.ring; omega
  simp [slot,show Site.ring 56 r ≠ 0 by omega,
    show Site.ring 56 r ≠ 8 by omega,
    show ¬Site.ring 56 r < 32 by omega,
    show ¬Site.ring 56 r < 56 by omega,
    show Site.ring 56 r < 80 by omega,
    show 3*(r/3)+(Site.ring 56 r-56)/8 = r by omega]

private theorem fit_entry (h : Site.entry t wins pc = some s) :
    Fits n k t wins ⟨0,0,pc⟩ s := by
  simp only [Site.entry] at h
  split at h <;> first | contradiction | split at h
  all_goals cases h
  all_goals simp [Fits,Site.sends,slot,Slot.Fits,namedSlot,sumSlot,entryPt]
  all_goals (try split_ifs) <;> omega

private theorem fit_drain (h : Site.drain n k t wins pc = some s) :
    Fits n k t wins ⟨n+1,0,pc⟩ s := by
  simp only [Site.drain] at h
  split at h <;> first | contradiction | split at h
  all_goals cases h
  all_goals simp [Fits,Site.sends,slot,Slot.Fits,namedSlot]
  all_goals first | tauto | split_ifs <;> omega

private theorem fit_loader (hi : i < n) (hk : 0 < k) (ht : t/32 = 14)
    (hj : Site.stage k j pc 428 509) (h : Site.loader k i j wins pc = some s) :
    Fits n k t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.loader] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals simp only [Fits,Site.sends]
  all_goals simp [Site.stage] at hj
  all_goals
    have hj' : j < k := by omega
    have e0 : 2*(i*k+j)/2 = i*k+j := by omega
    have e1 : (2*(i*k+j)+1)/2 = i*k+j := by omega
    try simp only [copy_slot,copySlot,e0,e1,quotient i hj',remainder i hj']
    simp [slot,Slot.Fits,ht,hi.ne]
    exact ⟨by assumption,by omega⟩

private theorem fit_mma (hk : 0 < k) (ht : t/32 = 12)
    (hj : Site.stage k j pc 753 989) (h : Site.mma k i j wins pc = some s) :
    Fits n k t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.mma] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals simp only [Fits,Site.sends]
  all_goals simp [Site.stage] at hj
  all_goals
    have e0 : 2*(i*k+j)/2 = i*k+j := by omega
    have e1 : 0 < j → (2*(i*k+j)-1)/2 = i*k+(j-1) := by omega
    have hdec : ∀ j', j' < k → (i*k+j')/k = i := fun _ h => quotient i h
    have hrem : ∀ j', j' < k → (i*k+j')%k = j' := fun _ h => remainder i h
    try simp only [release_slot,releaseSlot]
    simp (disch := omega) [slot,sumSlot,e0,e1,hdec,hrem,Slot.Fits,ht]
    all_goals (try split_ifs) <;> (try simp) <;> first | omega | exact ⟨by assumption,by omega⟩

set_option maxHeartbeats 600000 in
private theorem fit_softmax (hk : 0 < k) (ht : t < 256)
    (hj : Site.stage k j pc 2531 3449) (h : Site.softmax k i j t wins pc = some s) :
    Fits n k t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.softmax] at h
  split at h <;> first | (split at h <;> cases h) | cases h
  all_goals simp only [Fits,Site.sends]
  all_goals simp [Site.stage] at hj
  all_goals
    have hdec : ∀ k', j < k' → (i*k'+j)/k' = i := fun _ h => quotient i h
    have hrem : ∀ k', j < k' → (i*k'+j)%k' = j := fun _ h => remainder i h
    have he : t/128 = 0 ∨ t/128 = 1 := by omega
    rcases he with he | he <;> simp (disch := omega) [slot,namedSlot,sumSlot,hdec,hrem,Slot.Fits,he]
    all_goals (try split_ifs) <;> (try simp) <;> first | omega | exact ⟨by omega,by assumption,by omega⟩

private theorem fit_correction (hk : 0 < k) (ht : t/128 = 2)
    (hj : Site.stage k j pc 3562 4019) (h : Site.correction k i j t pc = some s) :
    Fits n k t wins ⟨i+1,j,pc⟩ s := by
  simp only [Site.correction] at h
  split at h <;> cases h
  all_goals simp only [Fits,Site.sends]
  all_goals simp [Site.stage] at hj
  all_goals
    have hdec : ∀ k' j', j' < k' → (i*k'+j')/k' = i := fun _ _ h => quotient i h
    have hrem : ∀ k' j', j' < k' → (i*k'+j')%k' = j' := fun _ _ h => remainder i h
    have hsub : ∀ k', 0 < j → i*k'+j-1 = i*k'+(j-1) := by intros; omega
    simp (disch := omega) [slot,namedSlot,sumSlot,corrSlot,hsub,hdec,hrem,Slot.Fits]
    all_goals (try split_ifs) <;> (try simp) <;> omega

private theorem fit_epilogue (ht : t/32 = 13) (h : Site.epilogue i t pc = some s) :
    Fits n k t wins ⟨i+1,0,pc⟩ s := by
  simp only [Site.epilogue] at h
  split at h <;> cases h
  all_goals simp [Fits,Site.sends,slot,Slot.Fits]
  all_goals omega

theorem fits (hk : 0 < k) (h : siteAt n k t wins p = some s) : Fits n k t wins p s := by
  obtain ⟨_|i,j,pc⟩ := p
  · simp only [siteAt,ite_true] at h
    split at h <;> first | contradiction | subst j; exact fit_entry h
  simp only [siteAt,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one] at h
  split at h
  · simp only [Site.tile] at h
    split_ifs at h <;> first
      | exact fit_softmax hk (by assumption) (by assumption) h
      | exact fit_correction hk (by omega) (by assumption) h
      | exact fit_mma hk (by omega) (by assumption) h
      | subst j; exact fit_epilogue (by omega) h
      | exact fit_loader (by omega) hk (by omega) (by assumption) h
  split at h <;> try contradiction
  rename_i he
  obtain ⟨he,rfl⟩ := he
  cases he
  exact fit_drain h

theorem unique {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} (f : Profile ℓ runs) :
    Unique f (fun _ => True) := by
  intro t u p p' s s' w m j _ hc hl hs hl' hs'
  have h := (fits (keys_range ℓ).1 hl).get hs
  rw [hc] at h
  exact Slot.unique hc h ((fits (keys_range ℓ).1 hl').get hs')

end Lachesis.FA4.Protocol
