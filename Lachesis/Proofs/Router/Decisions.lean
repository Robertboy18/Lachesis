import Proofs.Router.Token

/-!
# From per-lane offers to the three ordered selections

The store at the group leader gives precisely the value later loaded
by lane g of warp zero. The four subsequent loads per lane likewise
recover the actual biased scores, with negative infinity for padding.
This is where the ranking results meet the memory and warp semantics.
-/

namespace Lachesis.Router
open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {c : Fin ℓ.nctas} {q : Fin 32} {g s : Nat}

namespace Token
variable (b : Token (ℓ := ℓ) d runs G c)

theorem pairRounds (hg : g < 8) :
    Key.PairRounds b.score g (pairSteps (wire (ℓ := ℓ) runs c g)) := by
  refine ⟨rfl,all_rounds ?_⟩
  intro q
  let i := 32*g + q.val
  have hi : i < 256 := by unfold i; omega
  have h := (b.words i).pair
  have hq : (b.lane i).env.lane = q := Fin.ext (by rw [b.lane_number i hi]; unfold i; omega)
  unfold PairSent at h
  rw [hq,b.offers i hi,show i/32 = g by unfold i; omega,b.tid i hi] at h
  exact h

include b in
theorem sum (hg : g < 8) : ∃ v, GroupSum (wire (ℓ := ℓ) runs c g) v ∧
    PublishedWord (ℓ := ℓ) runs c (512+g) v := by
  have hl := (b.words (32*g)).sum.1
  rw [b.offers _ (by omega),show 32*g/32 = g by omega] at hl
  let i := 32*g + leader (wire (ℓ := ℓ) runs c g)
  have hi : i < 256 := by unfold i; omega
  have hw := (b.words i).sum.2
  rw [b.offers i hi,b.tid i hi,show i/32 = g by unfold i; omega,b.tape,b.cta] at hw
  obtain ⟨v,hv,hs⟩ := hw (by unfold i; omega)
  exact ⟨v,hv,AluOp.gives_f32_lt hv,_,b.cta i,hs⟩

include b in
theorem groupRounds {t : Nat → Nat}
    (h : ∀ g < 8, PublishedWord (ℓ := ℓ) runs c (512+g) (t g)) :
    Key.GroupRounds t (groupSteps (wire (ℓ := ℓ) runs c 0)) := by
  refine ⟨rfl,all_rounds ?_⟩
  intro q
  obtain ⟨v,hv,hs⟩ := (b.routed q).groups
  unfold GroupRead at hv
  rw [b.tid q (by omega),Nat.mod_eq_of_lt q.isLt] at hv
  have eq : v = if q.val < 8 then t q.val else 4286578688 := by
    split
    next hi => exact b.read (by rwa [ite_eq_left hi] at hv) (h q hi)
    next hi => rwa [ite_eq_right hi] at hv
  unfold GroupsSent at hs
  rw [b.zero,b.first,eq] at hs
  exact hs

private theorem candidate (h : CandidateScore (b.lane q) g s) :
    Key.encode s (expertId (b.lane q) g) = Key.candidate b.score g q := by
  unfold CandidateScore at h
  have hid : expertId (b.lane q) g = 32*g + q.val := by
    rw [expertId,b.tid q (by omega),Nat.mod_eq_of_lt q.isLt]
  rw [hid] at h
  rw [Key.candidate,hid]
  by_cases hg : g < 8
  · rw [ite_eq_left hg] at h ⊢
    rw [b.read h (b.scores (i := 32*g + q.val) (by omega)).2.1]
  · rw [ite_eq_right hg] at h ⊢
    rw [h]

theorem expertRounds :
    let u := wire (ℓ := ℓ) runs c 0
    Key.ExpertRounds b.score (Key.indices (groupSteps u)) (expertSteps u) := by
  intro u
  refine ⟨rfl,selected u 7,selected u 9,selected u 11,selected u 13,rfl,all_rounds ?_⟩
  intro q
  have h := (b.routed q).experts
  rw [b.first q] at h
  obtain ⟨a₀,a₁,a₂,a₃,h₀,h₁,h₂,h₃,hs⟩ := h
  rw [b.candidate h₀,b.candidate h₁,b.candidate h₂,b.candidate h₃,
    b.first q,b.zero q,expertId,b.tid q (by omega),Nat.mod_eq_of_lt q.isLt] at hs
  exact hs

end Token

#print axioms Token.pairRounds
#print axioms Token.sum
#print axioms Token.groupRounds
#print axioms Token.expertRounds

end Lachesis.Router
