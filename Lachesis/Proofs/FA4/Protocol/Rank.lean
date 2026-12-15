import Proofs.FA4.Protocol.Points

/-!
# Ranking a stall's pending waits

Within a tile, use one round per key block and one for the tile's tail.
The late wait on word 200 of the second softmax group needs the first
correction warp group in the *next* round. The two uses of CTA barrier 2
split the entry and exit into arrivals and returns, at different PCs per
role. Break ties by the point and record stage. A finite set of events
suffices to turn this order into a natural number rank.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Front

/-- Within a tile, epochs 0..7 of each round. -/
def tileTime (k warp j pc : Nat) : Nat :=
  let late := if j = 0 then 2397 ≤ pc else 3309 ≤ pc
  let pivot := if j = 0 then 3559 else if j < k then 3787 else 4391
  if warp < 4 then 8 * min j k + (if j < k ∧ late then 6 else 2)
  else if warp < 8 then 8 * min (if late then j+1 else j) k + 4
  else if warp < 12 then 8 * min j k + (if j ≤ k ∧ pc < pivot then 3 else 5)
  else if warp = 12 then 8 * min j k + 1
  else if warp = 13 then 8 * k + 7
  else 8 * min j k

/-- Split a role at the return stage of CTA barrier 2. -/
def splitAt (cut : Nat) (p : Point) (stage : Nat) : Nat :=
  if p.inner ≠ 0 ∨ cut < p.pc ∨ cut = p.pc ∧ 3 ≤ stage then 1 else 0

def epoch (n k warp : Nat) (p : Point) (stage : Nat) : Nat :=
  if p.outer = 0 then
    splitAt (if warp < 8 then 1114 else if warp < 12 then 3461 else 558) p stage
  else if p.outer ≤ n then
    2 + 8*((p.outer-1)*(k+1)) + tileTime k warp p.inner p.pc
  else 2 + 8*(n*(k+1)) +
    if p.outer = n+1 then
      splitAt (if warp < 8 then 3456 else if warp < 12 then 4800 else 1107) p stage
    else 2

def Earlier (n k w : Nat) (p : Point) (j w' : Nat) (p' : Point) (j' : Nat) : Prop :=
  epoch n k w p j < epoch n k w' p' j' ∨
  epoch n k w p j = epoch n k w' p' j' ∧ (p < p' ∨ p = p' ∧ j < j')

variable {n k w w' w'' i j j' j'' : Nat} {p p' p'' : Point}

private theorem splitAt_le (cut : Nat) (p : Point) (j : Nat) : splitAt cut p j ≤ 1 := by
  unfold splitAt; split <;> omega

private theorem splitAt_mono (cut : Nat) (h : p < p' ∨ p = p' ∧ j < j') (ho : p.outer = p'.outer) :
    splitAt cut p j ≤ splitAt cut p' j' := by
  change Point.Lt p p' ∨ p = p' ∧ j < j' at h
  unfold Point.Lt at h
  unfold splitAt
  split <;> split <;> grind

private theorem tileTime_lt (k w j pc : Nat) : tileTime k w j pc < 8*(k+1) := by
  unfold tileTime
  dsimp only
  split_ifs <;> omega

private theorem tileTime_mono {pc pc' : Nat} (h : j < j' ∨ j = j' ∧ pc ≤ pc') :
    tileTime k w j pc ≤ tileTime k w j' pc' := by
  by_cases hw : w < 4
  · simp only [tileTime, hw, ite_true]
    split_ifs <;> omega
  by_cases hw' : w < 8
  · simp only [tileTime, hw, hw', ite_false, ite_true]
    split_ifs <;> omega
  by_cases hw'' : w < 12
  · simp only [tileTime, hw, hw', hw'', ite_false, ite_true]
    split_ifs <;> omega
  simp only [tileTime, hw, hw', hw'', ite_false]
  split_ifs <;> omega

/-- All events before the drain fall below the start of the next tile. -/
theorem epoch_lt (r : Point) (k w l : Nat) (hr : r.outer ≤ n) :
    epoch n k w r l < 2 + 8*(r.outer*(k+1)) := by
  unfold epoch
  split
  · exact lt_of_le_of_lt (splitAt_le ..) (by omega)
  · have he : r.outer*(k+1) = (r.outer-1)*(k+1) + (k+1) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ r.outer)]
    rw [he]
    have := tileTime_lt k w r.inner r.pc
    omega

private theorem epoch_mono (n k w : Nat) (h : p < p' ∨ p = p' ∧ j < j') :
    epoch n k w p j ≤ epoch n k w p' j' := by
  have h₀ := h
  change Point.Lt p p' ∨ p = p' ∧ j < j' at h₀
  unfold Point.Lt at h₀
  have hle : p.outer ≤ p'.outer := by grind
  by_cases heq : p.outer = p'.outer
  · have hi : p.inner < p'.inner ∨ p.inner = p'.inner ∧ p.pc ≤ p'.pc := by grind
    simp only [epoch,heq]
    split_ifs <;> first
      | exact splitAt_mono _ h heq
      | exact Nat.add_le_add_left (tileTime_mono hi) _
      | exact Nat.add_le_add_left (splitAt_mono _ h heq) _
      | exact Nat.le_refl _
  by_cases hpn : p.outer ≤ n
  · have hu := epoch_lt p k w j hpn
    conv_rhs => unfold epoch
    split
    · omega
    · split
      · have := Nat.mul_le_mul_right (k+1) (by omega : p.outer ≤ p'.outer-1)
        omega
      · have := Nat.mul_le_mul_right (k+1) hpn
        omega
  simp only [epoch,show p.outer ≠ 0 by omega, show p'.outer ≠ 0 by omega, hpn,
    show ¬p'.outer ≤ n by omega, show p'.outer ≠ n+1 by omega, ite_false]
  split
  · exact Nat.add_le_add_left (le_trans (splitAt_le ..) (by decide)) _
  · exact Nat.le_refl _

theorem Earlier.local_lt (n k w : Nat) (h : p < p' ∨ p = p' ∧ j < j') :
    Earlier n k w p j w p' j' :=
  (epoch_mono n k w h).lt_or_eq.imp_right (fun he => ⟨he,h⟩)

theorem Earlier.trans (h : Earlier n k w p j w' p' j')
    (h' : Earlier n k w' p' j' w'' p'' j'') : Earlier n k w p j w'' p'' j'' := by
  unfold Earlier at *
  rcases h with h | ⟨he,h⟩ <;> rcases h' with h' | ⟨he',h'⟩
  · exact .inl (lt_trans h h')
  · exact .inl (lt_of_lt_of_eq h he')
  · exact .inl (lt_of_eq_of_lt he h')
  refine .inr ⟨he.trans he', ?_⟩
  rcases h with h | ⟨rfl,h⟩ <;> rcases h' with h' | ⟨rfl,h'⟩
  · exact .inl (Point.trans h h')
  · exact .inl h
  · exact .inl h'
  · exact .inr ⟨rfl,lt_trans h h'⟩

theorem Earlier.irrefl (n k w p j) : ¬Earlier n k w p j w p j := by
  simp [Earlier, Point.irrefl]

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {a q : E} {rank : E → Nat}

def Ranked (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (rank : E → Nat) : Prop :=
  ∀ {t t' : Thread ℓ} {p p' j j' a q}, At f G t p j a → At f G t' p' j' q → t.1 = t'.1 →
    Earlier (passes ℓ t.1.val) (keys ℓ) (t.2.val/32) p j (t'.2.val/32) p' j' → rank a < rank q

theorem Ranked.before (hr : Ranked f G rank)
    (ha : At f G t p j a) (hq : At f G t' p' j' q) (hc : t.1 = t'.1)
    (hw : t.2.val/32 = t'.2.val/32) (hlt : p < p' ∨ p = p' ∧ j < j') : rank a < rank q := by
  apply hr ha hq hc
  rw [hw]; exact Earlier.local_lt _ _ _ hlt

theorem At.unique (ha : At f G t p j a) (hb : At f G t' p' j' a) :
    t = t' ∧ p = p' ∧ j = j' := by
  obtain ⟨i,x,_,rfl,he⟩ := ha
  obtain ⟨i',y,_,rfl,he'⟩ := hb
  rw [he] at he'
  cases he'
  exact ⟨rfl,rfl,rfl⟩

theorem ranked (f : Profile ℓ runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) : ∃ rank, Ranked f G rank := by
  classical
  let A := hx.finite_noninitial.toFinset
  let prior := fun q : E => A.filter fun a => ∃ t t' : Thread ℓ, ∃ p p' j j',
    At f G t p j a ∧ At f G t' p' j' q ∧ t.1 = t'.1 ∧
    Earlier (passes ℓ t.1.val) (keys ℓ) (t.2.val/32) p j (t'.2.val/32) p' j'
  refine ⟨fun a => (prior a).card, ?_⟩
  intro t t' p p' j j' a q ha hq hc he
  apply Finset.card_lt_card
  refine ⟨fun b hb => ?_, fun hsub => ?_⟩
  · obtain ⟨hb,u,v,r,s,k,l,hr,hs,hu,hl⟩ := Finset.mem_filter.mp hb
    obtain ⟨rfl,rfl,rfl⟩ := At.unique hs ha
    rw [hu] at hl
    exact Finset.mem_filter.mpr ⟨hb,u,t',r,p',k,j',hr,hq,hu.trans hc,by rw [hu]; exact hl.trans he⟩
  · have hm : a ∈ A := by
      obtain ⟨_,_,_,_,h⟩ := ha
      exact hx.finite_noninitial.mem_toFinset.mpr (Exec.not_init_own h)
    have hb : a ∈ prior q := Finset.mem_filter.mpr ⟨hm,t,t',p,p',j,j',ha,hq,hc,he⟩
    obtain ⟨_,u,v,r,s,k,l,hr,hs,_,hl⟩ := Finset.mem_filter.mp (hsub hb)
    obtain ⟨rfl,rfl,rfl⟩ := At.unique hr hs
    exact Earlier.irrefl _ _ _ _ _ hl

end Lachesis.FA4.Protocol
