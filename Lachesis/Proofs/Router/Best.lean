import Proofs.Router.Ranking
import Proofs.Router.Normalization
import Proofs.Router.Columns

/-!
# Reading the order of finite scores

A smaller index wins a tie of identical words. Positive zero wins over
negative zero, because the sortable words distinguish them. The rank
is numerical on all finite inputs, including subnormal values.
-/

namespace Lachesis.Router
open Front
open Lachesis.Float (f32)

/-- The first score is at least the second in real value. For equal
words the first index is smaller. A negative zero cannot beat a
positive zero. -/
def Ahead (score : Nat → Nat) (i j : Nat) : Prop :=
  ((f32.ex false (score j)).toRat : ℝ) ≤ ((f32.ex false (score i)).toRat : ℝ) ∧
  (score i = score j → i < j) ∧ (score i = 0x80000000 → score j ≠ 0)

/-- The `n` distinct best candidates in descending order. -/
structure Best (n : Nat) (domain : Finset Nat) (score : Nat → Nat) (xs : List Nat) : Prop where
  length : xs.length = n
  distinct : xs.Nodup
  from_domain : ∀ i ∈ xs, i ∈ domain
  sorted : xs.Pairwise (Ahead score)
  best : ∀ i ∈ xs, ∀ j ∈ domain, j ∉ xs → Ahead score i j

variable {n k i j : Nat} {s : Nat → Nat} {domain : Finset Nat} {xs : List Nat}

private theorem ahead (hi : i < k) (hj : j < k) (hk : k ≤ 65536)
    (hs : Key.FiniteScores k s) (h : Key.encode (s j) j < Key.encode (s i) i) :
    Ahead s i j := by
  obtain ⟨hi',hif⟩ := hs i hi
  obtain ⟨hj',hjf⟩ := hs j hj
  have h₁ : j ≤ 65535 := by omega
  have h₂ : i ≤ 65535 := by omega
  refine ⟨Key.numeric_order h₁ h₂ hj' hi' hjf hif h,?_,?_⟩
  · rw [Key.encode_lt_iff h₁ h₂] at h
    intro he
    simpa [he] using h
  · intro he hn
    rw [Key.encode_lt_iff h₁ h₂,he,hn] at h
    exact (by decide : ¬(Key.score 0 < Key.score 0x80000000 ∨
      Key.score 0 = Key.score 0x80000000)) (h.imp_right And.left)

theorem Key.Top.best (h : Key.Top domain (fun i => Key.encode (s i) i) xs)
    (hn : xs.length = n) (hk : k ≤ 65536) (hs : Key.FiniteScores k s)
    (hdom : ∀ i ∈ domain, i < k) : Best n domain s xs :=
  ⟨hn,h.nodup,h.mem,
    h.descending.imp_of_mem fun ha hb =>
      ahead (hdom _ (h.mem _ ha)) (hdom _ (h.mem _ hb)) hk hs,
    fun i hi j hj hne => ahead (hdom _ (h.mem _ hi)) (hdom _ hj) hk hs (h.dominates i hi j hj hne)⟩

/-- Under the finite score premise, the group sum uses the two best
experts in that group. All eight normalized weights use the uncorrected
sigmoids of their selected experts. -/
structure Ranked (ℓ : KLaunch) (sigmoid score sums : Nat → Nat)
    (groups ids : List Nat) (weights : Fin 32 → Nat) : Prop where
  group_sum : ∀ g < 8, ∃ winners, Best 2 (Key.pool [g]) score winners ∧
    (AluOp.flt .add f32 1 .rn true false).gives (winners.map score) (sums g)
  shortlist : Best 4 (Finset.range 8) sums groups
  candidates : (Key.pool groups).card = 128
  experts : Best 8 (Key.pool groups) score ids
  normalization : WarpWeights ℓ (picked sigmoid ids) weights

variable {ℓ : KLaunch} {v t : Nat → Nat} {gs : List Nat} {w : Fin 32 → Nat}
  {pairs : Nat → List (Offers × Offers)} {groups experts : List (Offers × Offers)}

private theorem pool_limit (h : ∀ g ∈ gs, g < 8) (i : Nat) (hi : i ∈ Key.pool gs) : i < 256 := by
  have := h _ (Key.mem_pool.mp hi)
  omega

theorem ranked (hp : ∀ g < 8, Key.PairRounds s g (pairs g) ∧
      (AluOp.flt .add f32 1 .rn true false).gives
        ((pairs g).map fun r => Key.unscore (reduxOf (.max 32 false) 0 r.1)) (t g))
    (hg : Key.GroupRounds t groups) (he : Key.ExpertRounds s (Key.indices groups) experts)
    (hw : WarpWeights ℓ (picked (fun i => if i < 256 then v i else s (i-256))
      (Key.indices experts)) w)
    (hs : Key.FiniteScores 256 s) (ht : Key.FiniteScores 8 t) :
    Ranked ℓ v s t (Key.indices groups) (Key.indices experts) w := by
  obtain ⟨h₂,l₄,_,h₄,hcard,l₈,_,h₈⟩ := Key.routing hp hg he hs ht
  have limit := pool_limit (gs := Key.indices groups)
    (fun g h => Finset.mem_range.mp (h₄.mem g h))
  refine ⟨?_,h₄.best l₄ (by decide) ht (fun _ h => Finset.mem_range.mp h),
    hcard,h₈.best l₈ (by decide) hs limit,?_⟩
  · intro g hg
    obtain ⟨hlen,hbest,hadd⟩ := h₂ g hg
    exact ⟨_,hbest.best hlen (by decide) hs
      (pool_limit (fun i hi => (List.mem_singleton.mp hi).symm ▸ hg)),hadd⟩
  · have eq : picked (fun i => if i < 256 then v i else s (i-256)) (Key.indices experts) =
        picked v (Key.indices experts) := by
      funext q
      unfold picked
      split
      next hq =>
        have hi : q.val < (Key.indices experts).length := by omega
        have hr := limit _ (h₈.mem _ (List.getElem_mem hi))
        simp only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some,ite_eq_left hr]
      · rfl
    rwa [eq] at hw

#print axioms ranked

end Lachesis.Router
