import Proofs.Router.Token

/-!
# From the selected IDs to final allocation bytes

All 32 lanes execute the reduction. Lanes 0 through 7 read the word
at their own winning ID, the rest contribute zero. For an exceptional
ID in [256,287] the word is in the biased array. Ordinary routing
reads only from the first, uncorrected sigmoid array.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {c : Fin ℓ.nctas} {q : Fin 32} {i id v w : Nat}

/-- Packed (BF16 weight, int16 expert ID) and separate BF16 weights.
Both arrays have a row stride of eight plus the number appended. -/
def FinalColumn (ℓ : KLaunch) (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (token slot id weight : Nat) : Prop :=
  let i := token*(8+fused ℓ) + slot
  (ptr ℓ .packed ≠ 0 → FinalValue ℓ G .packed 2 (4*i) weight ∧
    FinalValue ℓ G .packed 2 (4*i+2) id) ∧
  (ptr ℓ .weights ≠ 0 → FinalValue ℓ G .weights 2 (2*i) weight)

/-- Every requested output column. The optional replay array has stride
eight. Appended experts have IDs starting at 256 and BF16 weight one. -/
def Outputs (ℓ : KLaunch) (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E)
    (token : Nat) (ids : List Nat) (weights : Fin 32 → Nat) : Prop :=
  (∀ q : Fin 32, q.val < 8 →
    FinalColumn ℓ G token q (ids.getD q 0) (weights q) ∧
    (ptr ℓ .replay ≠ 0 → FinalValue ℓ G .replay 2 (2*(8*token + q.val)) (ids.getD q 0))) ∧
  ∀ j < fused ℓ, FinalColumn ℓ G token (8+j) (256+j) 0x3f80

/-- The selected values, padded to a warp. -/
def picked (v : Nat → Nat) (ids : List Nat) (q : Fin 32) : Nat :=
  if q.val < 8 then v (ids.getD q 0) else 0

namespace Token
variable (b : Token (ℓ := ℓ) d runs G c)

private theorem privateId (hq : q.val < 8)
    (h : Stored (b.lane q).rs (b.lane q).rs.length (localWord (b.lane q).t q) id) :
    id = (Key.indices (expertSteps (wire (ℓ := ℓ) runs c 0))).getD q 0 := by
  have hs := (b.routed q).saved
  rw [b.first q] at hs
  let xs := Key.indices (expertSteps (wire (ℓ := ℓ) runs c 0))
  have hi : q.val < xs.length := hq
  have hs' := hs.get (i := q.val) hi
  rw [Nat.zero_add,b.tape] at hs'
  rw [b.tape] at h
  have hn : localWord (b.lane q).t q ≠ [] := by simp [localWord]
  have he : id = xs[q.val] := h.unique (b.lane q).hc b.trace hn hs'
  change id = xs.getD q 0
  simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using he

private theorem scoreRead (hr : SharedRead (b.lane q) id v) (hi : id ≤ 287) :
    v = if id < 256 then b.sigmoid id else b.score (id-256) := by
  split
  next hl => exact b.read hr (b.scores hl).1
  next hl =>
    have hw := (b.scores (i := id-256) (by omega)).2.1
    rw [show 256+(id-256) = id by omega] at hw
    exact b.read hr hw

private theorem half {x : Tensor} {off : Nat}
    (h : OutputStore (b.lane q) x 2 off w) (hw : w < 2^16) :
    FinalValue ℓ G x 2 off w := by
  have h' := h.final b.hr b.he b.ha b.trace (b.tape q)
  rwa [Nat.mod_eq_of_lt (show w < 2^(8*2) from hw)] at h'

private theorem column (h : OutputsWritten (b.lane q) id w)
    (hi : id ≤ 287) (hw : w < 2^16) (hq : q.val < 8) :
    FinalColumn ℓ G c q id w ∧
      (ptr ℓ .replay ≠ 0 → FinalValue ℓ G .replay 2 (2*(8*c.val+q.val)) id) := by
  have ht : (b.lane q).t.2.val < 8 := by rw [b.tid q (by omega)]; exact hq
  have hp := h.packed ht
  have hs := h.weights ht
  have hr := h.replay ht
  rw [b.cta,b.tid q (by omega)] at hp hs hr
  exact ⟨⟨fun hn => ⟨b.half (hp hn).1 hw,b.half (hp hn).2 (by omega)⟩,
    fun hn => b.half (hs hn) hw⟩,fun hn => b.half (hr hn) (by omega)⟩

private theorem appended (h : OutputsWritten (b.lane q) id w) (hq : q.val < fused ℓ) :
    FinalColumn ℓ G c (8+q.val) (256+q.val) 0x3f80 := by
  have ht : (b.lane q).t.2.val < fused ℓ := by rw [b.tid q (by omega)]; exact hq
  have hp := h.appendedPair ht
  have hs := h.appendedWeight ht
  rw [b.cta,b.tid q (by omega)] at hp hs
  exact ⟨fun hn => ⟨b.half (hp hn).1 (by decide),b.half (hp hn).2 (by omega)⟩,
    fun hn => b.half (hs hn) (by decide)⟩

/-- The PTX feeds every selected word to exactly one lane of the
butterfly. This statement includes NaNs and any padding winner. -/
theorem outputs :
    let ids := Key.indices (expertSteps (wire (ℓ := ℓ) runs c 0))
    ∃ weights, Outputs ℓ G c ids weights ∧
      WarpWeights ℓ (picked (fun i => if i < 256 then b.sigmoid i else b.score (i-256)) ids)
        weights := by
  intro ids
  choose id v wt h using fun q => (b.routed q).output
  have result (q : Fin 32) :
      v q = picked (fun i => if i < 256 then b.sigmoid i else b.score (i-256)) ids q ∧
      (q.val < 8 → id q = ids.getD q 0) := by
    have hr := (h q).2.2.1
    rw [b.tid q (by omega),Nat.mod_eq_of_lt q.isLt] at hr
    unfold picked
    by_cases hq : q.val < 8
    · rw [ite_eq_left hq] at hr ⊢
      have hi : id q = ids.getD q 0 := b.privateId hq hr.1
      exact ⟨by rw [← hi]; exact b.scoreRead hr.2 (h q).1,fun _ => hi⟩
    · rw [ite_eq_right hq] at hr ⊢
      exact ⟨hr.2,fun hh => (hq hh).elim⟩
  refine ⟨wt,⟨?_,?_⟩,warp_weights (u := wire (ℓ := ℓ) runs c 0) ?_⟩
  · intro q hq
    rw [← (result q).2 hq]
    exact b.column (h q).2.2.2.2 (h q).1 (h q).2.1 hq
  · intro j hj
    have hl := (b.lane 0).hc.limit
    let q : Fin 32 := ⟨j,by omega⟩
    exact b.appended (h q).2.2.2.2 hj
  · intro q
    have hw := (h q).2.2.2.1
    rw [b.first,b.zero,(result q).1] at hw
    exact hw

end Token

#print axioms Token.outputs

end Lachesis.Router
