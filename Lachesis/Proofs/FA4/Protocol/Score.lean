import Proofs.FA4.Protocol.Chain

/-! # Score, probability and result hand-offs

The two halves are indexed by `g < 2`. The score, sum, probability and
result words have bases 80, 96, 112 and 144 respectively.
-/

namespace Lachesis.FA4.Protocol

open Lachesis.Exec.Protocol

variable {n k i j g d u a : Nat}

private theorem key_lt (hi : i < n) (hj : j < k) : i*k+j < n*k :=
  (Nat.div_lt_iff_lt_mul (by omega)).mp (by simpa only [quotient i hj] using hi)

private theorem key_index (hk : 0 < k) (hu : u < n*k) :
    ∃ i j, i < n ∧ j < k ∧ u = i*k+j :=
  ⟨u/k,u%k,(Nat.div_lt_iff_lt_mul hk).mpr hu,Nat.mod_lt _ hk,by simpa only [Nat.mul_comm] using (Nat.div_add_mod u k).symm⟩

private theorem at_tile {t pc : Nat} {wins : Bool} (hi : i < n) :
    siteAt n k t wins ⟨i+1,j,pc⟩ = Site.tile k i j t wins pc := by
  simp [siteAt,show i+1 ≤ n by omega]

private theorem mma_at {t pc : Nat} {wins : Bool} (hi : i < n) (ht : t/32 = 12)
    (hj : Site.stage k j pc 753 989) :
    siteAt n k t wins ⟨i+1,j,pc⟩ = Site.mma k i j wins pc := by
  rw [at_tile hi]
  simp [Site.tile,show ¬t < 256 by omega,show ¬t < 384 by omega,show t < 416 by omega,hj]

private theorem softmax_at {t pc : Nat} {wins : Bool} (hi : i < n) (ht : t < 256)
    (hj : Site.stage k j pc 2531 3449) :
    siteAt n k t wins ⟨i+1,j,pc⟩ = Site.softmax k i j t wins pc := by
  rw [at_tile hi]
  simp [Site.tile,ht,hj]

private theorem correction_at {t pc : Nat} {wins : Bool} (hi : i < n) (ht : 256 ≤ t ∧ t < 384)
    (hj : Site.stage k j pc 3562 4019) :
    siteAt n k t wins ⟨i+1,j,pc⟩ = Site.correction k i j t pc := by
  rw [at_tile hi]
  simp [Site.tile,show ¬t < 256 by omega,ht.2,hj]

private theorem score_slot (hg : g < 2) :
    slot n k (.mb (80+8*g)) u 0 =
      .elect 12 ⟨u/k+1,u%k,if g = 0 then (if u%k = 0 then 677 else 875)
        else (if u%k = 0 then 738 else 974)⟩ := by
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals rfl

private theorem softmax_slot (hg : g < 2) (hd : d = 96 ∨ d = 112) (ha : a < 128) :
    slot n k (.mb (d+8*g)) u a =
      if d = 96 then .lane (128*g+a) ⟨u/k+1,u%k,if u%k = 0 then 2377 else 3291⟩
      else .elect (4*g+a) ⟨u/k+1,u%k,if u%k = 0 then 2394 else 3308⟩ := by
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals rcases hd with rfl | rfl <;> simp [slot,sumSlot,ha]

private theorem result_slot (hg : g < 2) :
    slot n k (.mb (144+8*g)) u 0 = .elect 12 ⟨u+1,k,if g = 0 then 1049 else 1091⟩ := by
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals rfl

private theorem correction_slot (hg : g < 2) (hj : 0 < j) (hk : j ≤ k) :
    slot n k (.mb (96+8*g)) (i*k+j) (128+a) =
      .lane (256+a) ⟨i+1,j,if g = 0 then (if j < k then 3785 else 4389)
        else (if j < k then 4014 else 4749)⟩ := by
  have hsub : i*k+j-1 = i*k+(j-1) := by omega
  have hlt : j-1 < k := by omega
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals
    simp (disch := omega) [slot,sumSlot,hsub,quotient i hlt,remainder i hlt,
      hj.ne',show j-1+1 = j by omega,show 128+(128+a) = 256+a by omega]

private theorem sum_seat (hg : g < 2) (ha : a < 256) :
    a < (Word.mb (96+8*g)).mode.slots := by
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals exact ha

/-- MMA consumes the sums and probabilities before publishing the next score or the tile result. -/
private theorem mma_wait {t : Nat} {wins : Bool} (hi : i < n) (hj : 0 < j) (hk : j ≤ k)
    (hg : g < 2) (hd : d = 96 ∨ d = 112) (ht : t/32 = 12) :
    ∃ pc, pc < (if j < k then (if g = 0 then 875 else 974) else (if g = 0 then 1049 else 1091)) ∧
      siteAt n k t wins ⟨i+1,j,pc⟩ = some (.wait (d+8*g) (i*k+j)) := by
  refine ⟨if j < k then
    (if d = 96 then (if g = 0 then 757 else 876) else (if g = 0 then 794 else 906))
    else (if d = 96 then (if g = 0 then 1001 else 1050) else (if g = 0 then 1038 else 1080)),?_⟩
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  all_goals
    rcases hd with rfl | rfl <;> by_cases h : j < k
    all_goals
      simp [h]
      rw [mma_at hi ht (by simp [Site.stage,hj,h]; all_goals omega)]
      rfl

/-- The first score of a tile follows the previous tile's tail wait. -/
private theorem mma_before_score (hi : i < n) (hj : j < k) (hg : g < 2) (hd : d = 96 ∨ d = 112) :
    BeforeSlot n k (.mb (d+8*g)) (i*k+j+1) (slot n k (.mb (80+8*g)) (i*k+j+1) 0) := by
  intro t wins p hf
  rw [score_slot hg] at hf
  by_cases h : j+1 < k
  · rw [show i*k+j+1 = i*k+(j+1) by omega,quotient i h,remainder i h] at hf
    obtain ⟨ht,_,rfl⟩ := hf
    obtain ⟨pc,hpc,hwait⟩ := mma_wait (wins := wins) hi (Nat.succ_pos j) (Nat.le_of_lt h) hg hd ht
    refine ⟨⟨i+1,j+1,pc⟩,.wait _ _,.inr ⟨rfl,.inr ⟨rfl,?_⟩⟩,?_,rfl⟩
    · simpa [h] using hpc
    · simpa only [Nat.add_assoc] using hwait
  · have hk : 0 < k := by omega
    have he : i*k+j+1 = (i+1)*k+0 := by rw [Nat.add_mul,Nat.one_mul]; omega
    rw [he,quotient (i+1) hk,remainder (i+1) hk] at hf
    obtain ⟨ht,_,rfl⟩ := hf
    obtain ⟨pc,_,hwait⟩ := mma_wait (wins := wins) hi hk (Nat.le_refl _) hg hd ht
    refine ⟨⟨i+1,k,pc⟩,.wait _ _,.inl (Nat.lt_succ_self _),?_,rfl⟩
    simpa only [Nat.add_assoc,show j+1 = k by omega] using hwait

private theorem mma_before_score_phase (hk : 0 < k) (hu : 0 < u) (hn : u ≤ n*k) (hg : g < 2)
    (hd : d = 96 ∨ d = 112) :
    BeforeSlot n k (.mb (d+8*g)) u (slot n k (.mb (80+8*g)) u 0) := by
  obtain ⟨i,j,hi,hj,he⟩ := key_index hk (by omega : u-1 < n*k)
  rw [show u = i*k+j+1 by omega]
  exact mma_before_score hi hj hg hd

private theorem softmax_before_arrive (hi : i < n) (hj : j < k) (hg : g < 2)
    (hd : d = 96 ∨ d = 112) (ha : a < (if d = 96 then 128 else 4)) :
    BeforeSlot n k (.mb (80+8*g)) (i*k+j+1) (slot n k (.mb (d+8*g)) (i*k+j) a) := by
  intro t wins p hf
  have hseat : a < 128 := by split at ha <;> omega
  rw [softmax_slot hg hd hseat,quotient i hj,remainder i hj] at hf
  have hfit : p = ⟨i+1,j,if d = 96 then (if j = 0 then 2377 else 3291)
      else (if j = 0 then 2394 else 3308)⟩ ∧ t < 256 ∧ t/128 = g := by
    rcases hd with rfl | rfl
    · obtain ⟨rfl,rfl⟩ := hf
      exact ⟨rfl,by omega,by omega⟩
    · obtain ⟨ht,_,rfl⟩ := hf
      have ha' : a < 4 := by simpa using ha
      exact ⟨rfl,by omega,by omega⟩
  obtain ⟨rfl,ht,he⟩ := hfit
  refine ⟨⟨i+1,j,if j = 0 then 1176 else 2531⟩,.wait _ _,?_,?_,rfl⟩
  · change Point.Lt _ _
    rcases hd with rfl | rfl <;> by_cases hz : j = 0 <;> simp [Point.Lt,hz]
  · by_cases hz : j = 0
    · rw [softmax_at hi ht (by simp [Site.stage,hz])]
      simp [Site.softmax,hz,he]
    · rw [softmax_at hi ht (by simp [Site.stage,hz]; omega)]
      simp [Site.softmax,hz,he]

private theorem mma_before_result (hi : i < n) (hj : 0 < j) (hk : j ≤ k) (hg : g < 2) :
    BeforeSlot n k (.mb (96+8*g)) (i*k+j) (slot n k (.mb (144+8*g)) i 0) := by
  intro t wins p hf
  rw [result_slot hg] at hf
  obtain ⟨ht,_,rfl⟩ := hf
  obtain ⟨pc,hpc,hwait⟩ := mma_wait (wins := wins) hi hj hk hg (.inl rfl) ht
  refine ⟨⟨i+1,j,pc⟩,.wait _ _,.inr ⟨rfl,?_⟩,hwait,rfl⟩
  by_cases h : j < k
  · exact .inl h
  · have he : j = k := by omega
    exact .inr ⟨he,by simpa [h] using hpc⟩

private theorem correction_before_tail_sum (hi : i < n) (hk : 0 < k) (hg : g < 2) (ha : a < 128) :
    BeforeSlot n k (.mb (144+8*g)) (i+1) (slot n k (.mb (96+8*g)) ((i+1)*k) (128+a)) := by
  intro t wins p hf
  rw [Nat.add_mul,Nat.one_mul,correction_slot hg hk (Nat.le_refl _)] at hf
  obtain ⟨rfl,rfl⟩ := hf
  refine ⟨⟨i+1,k,if g = 0 then 4038 else 4398⟩,.wait _ _,?_,?_,rfl⟩
  · change Point.Lt _ _
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    all_goals simp [Point.Lt]
  · obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    all_goals rw [correction_at hi (by omega) (by simp [Site.stage])]
    all_goals rfl

private theorem correction_before_sum (hi : i < n) (hj : 0 < j) (hk : j < k) (hg : g < 2)
    (ha : a < 128) :
    BeforeSlot n k (.bar (3+4*g+a/32)) (i*(k+1)+j+1)
      (slot n k (.mb (96+8*g)) (i*k+j) (128+a)) := by
  intro t wins p hf
  rw [correction_slot hg hj (Nat.le_of_lt hk)] at hf
  obtain ⟨rfl,rfl⟩ := hf
  refine ⟨⟨i+1,j,if g = 0 then 3562 else 3787⟩,.bar _ 64 true _ (32+(256+a)%32),?_,?_,rfl⟩
  · change Point.Lt _ _
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    all_goals simp [Point.Lt,hk]
  · obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    all_goals rw [correction_at hi (by omega) (by simp [Site.stage,hj,hk])]
    all_goals simp [Site.correction,show (256+a)/32%4 = a/32 by omega]

private theorem softmax_before_named (hi : i < n) (hj : 0 < j) (hk : j < k) (hg : g < 2)
    (ha : a < 4) :
    BeforeSlot n k (.mb (80+8*g)) (i*k+j+1)
      (slot n k (.bar (3+4*g+a)) (i*(k+1)+j) 0) := by
  intro t wins p hf
  have hj' : j < k+1 := by omega
  simp [slot,namedSlot,Slot.Fits,quotient i hj',remainder i hj',hj.ne',hk,
    show 3+4*g+a ≠ 2 by omega,show 3+4*g+a-3 = 4*g+a by omega] at hf
  obtain ⟨rfl,rfl⟩ := hf
  refine ⟨⟨i+1,j,2531⟩,.wait _ _,?_,?_,rfl⟩
  · change Point.Lt _ _
    simp [Point.Lt]
  · rw [softmax_at hi (by omega) (by simp [Site.stage,hj,hk])]
    simp [Site.softmax,show (32*(4*g+a))/128 = g by omega]

private theorem through_score {goal : Slot → Prop} (hi : i < n) (hj : j < k) (hg : g < 2)
    (hd : d = 96 ∨ d = 112) (ha : a < (if d = 96 then 128 else 4))
    (tail : Chain n k goal (slot n k (.mb (80+8*g)) (i*k+j) 0)) :
    Chain n k goal (slot n k (.mb (d+8*g)) (i*k+j) a) :=
  .via (seat := 0) (softmax_before_arrive hi hj hg hd ha) (Nat.lt_succ_self _) (Mode.valid_slots (Word.mode_valid _)) tail

private theorem reuse_score (hk : 0 < k) (hu : u < n*k) (hg : g < 2) :
    Reuse n k (.mb (80+8*g)) (u+1) 0 := by
  obtain ⟨i,j,hi,hj,rfl⟩ := key_index hk hu
  exact .via (seat := 0) (mma_before_score hi hj hg (.inl rfl)) (Nat.lt_succ_self _)
    (sum_seat hg (a := 0) (by decide)) (.here (softmax_before_arrive hi hj hg (.inl rfl) (by decide)))

private theorem reuse_softmax (hi : i < n) (hj : j < k) (hu : 0 < i*k+j) (hg : g < 2)
    (hd : d = 96 ∨ d = 112) (ha : a < (if d = 96 then 128 else 4)) :
    Reuse n k (.mb (d+8*g)) (i*k+j) a := by
  refine through_score hi hj hg hd ha (.here ?_)
  exact mma_before_score_phase (by omega) hu (Nat.le_of_lt (key_lt hi hj)) hg hd

private theorem reuse_correction (hi : i < n) (hj : 0 < j) (hk : j ≤ k) (hg : g < 2)
    (ha : a < 128) : Reuse n k (.mb (96+8*g)) (i*k+j) (128+a) := by
  by_cases h : j < k
  · refine .via (seat := 0) (correction_before_sum hi hj h hg ha) (Nat.lt_succ_self _) ?_ ?_
    · exact Mode.valid_slots (Word.mode_valid _)
    · refine .via (seat := 0) (softmax_before_named hi hj h hg (by omega : a/32 < 4)) (Nat.lt_succ_self _)
        (Mode.valid_slots (Word.mode_valid _)) (.here ?_)
      exact mma_before_score_phase (by omega) (by omega) (Nat.le_of_lt (key_lt hi h)) hg (.inl rfl)
  · have he : j = k := by omega
    subst j
    rw [show i*k+k = (i+1)*k by simp [Nat.add_mul]]
    refine .via (seat := 0) (correction_before_tail_sum hi hj hg ha) (Nat.lt_succ_self _)
      (Mode.valid_slots (Word.mode_valid _)) (.here ?_)
    simpa only [Nat.add_mul,Nat.one_mul] using (mma_before_result hi hj (Nat.le_refl _) hg)

private theorem reuse_result (hi : i+1 < n) (hk : 0 < k) (hg : g < 2) :
    Reuse n k (.mb (144+8*g)) (i+1) 0 := by
  refine .via (mma_before_result hi (j := 1) (by decide) (by omega) hg) (Nat.lt_succ_self _)
    (sum_seat hg (a := 128) (by decide)) (.here ?_)
  exact correction_before_tail_sum (a := 0) (by omega) hk hg (by decide)

section Protection

variable {t b m : Nat} {p : Point} {w : Word}

private theorem protect_seat (ha : a < w.mode.slots) (h : Chain n k (Guards t p) (slot n k w m a)) :
    Protected n k t p w m :=
  ⟨a,ha,fun _ _ _ _ _ _ => h⟩

private theorem send_within_tiles {wins : Bool} {s : Site} (hb : 80 ≤ b)
    (hl : siteAt n k t wins p = some s) (hs : s.sends = some (.mb b,m,a)) : p.outer ≤ n := by
  by_contra! hn
  obtain ⟨x,j,pc⟩ := p
  change n < x at hn
  simp only [siteAt,show x ≠ 0 by omega,show ¬x ≤ n by omega,ite_false] at hl
  split at hl <;> try contradiction
  simp only [Site.drain] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.sends] at hs
  omega

/-- A seat beyond the last tile cannot be used to answer a wait. -/
private theorem protect_absent (hk : 0 < k) (hb : 80 ≤ b) (ha : a < (Word.mb b).mode.slots)
    (h : ∀ t wins p, (slot n k (.mb b) m a).Fits t wins p → n < p.outer) :
    Protected n k t p (.mb b) m := by
  refine ⟨a,ha,?_⟩
  intro t wins p s hl hs
  exact (Nat.not_lt_of_ge (send_within_tiles hb hl hs) (h _ _ _ ((fits hk hl).get hs))).elim

private theorem protect_softmax (hi : i < n) (hj : j < k) (hg : g < 2) (ht : t/128 = g) :
    Protected n k t ⟨i+1,j,if j = 0 then 1176 else 2531⟩ (.mb (80+8*g)) (i*k+j+1) := by
  have hk : 0 < k := by omega
  by_cases h : (i*k+j+1)/k < n
  · refine protect_seat (a := 0) (Mode.valid_slots (Word.mode_valid _)) (.via
      (mma_before_score hi hj hg (.inl rfl)) (Nat.lt_succ_self _)
      (sum_seat hg (a := t%128) (by omega)) (.here ?_))
    rw [softmax_slot hg (.inl rfl) (a := t%128) (by omega),quotient i hj,remainder i hj]
    change 128*g+t%128 = t ∧ Point.Lt _ _
    refine ⟨by rw [← ht]; exact Nat.div_add_mod t 128,?_⟩
    by_cases hz : j = 0 <;> simp [Point.Lt,hz]
  · apply protect_absent hk (by omega) (a := 0) (Mode.valid_slots (Word.mode_valid _))
    intro v wins q hf
    rw [score_slot hg] at hf
    obtain ⟨_,_,rfl⟩ := hf
    change n < (i*k+j+1)/k+1
    omega

private theorem protect_mma {pc : Nat} (hi : i < n) (hj : 0 < j) (hj' : j ≤ k) (hg : g < 2)
    (hd : d = 96 ∨ d = 112) (ht : t/32 = 12) (hp : j < k → pc < if g = 0 then 875 else 974) :
    Protected n k t ⟨i+1,j,pc⟩ (.mb (d+8*g)) (i*k+j) := by
  have ha : 0 < (if d = 96 then 128 else 4) := by split <;> decide
  have hk : 0 < k := by omega
  by_cases h : j < k
  · refine protect_seat (a := 0) (Mode.valid_slots (Word.mode_valid _)) (through_score hi h hg hd ha (.here ?_))
    rw [score_slot hg,quotient i h,remainder i h]
    change 12 = t/32 ∧ Point.Lt _ _
    exact ⟨ht.symm,.inr ⟨rfl,.inr ⟨rfl,by simpa only [hj.ne',ite_false] using hp h⟩⟩⟩
  · rw [show i*k+j = (i+1)*k+0 by rw [Nat.add_mul,Nat.one_mul]; omega]
    by_cases hn : i+1 < n
    · refine protect_seat (a := 0) (Mode.valid_slots (Word.mode_valid _)) (through_score hn hk hg hd ha (.here ?_))
      rw [score_slot hg,quotient (i+1) hk,remainder (i+1) hk]
      exact ⟨ht.symm,.inl (Nat.lt_succ_self _)⟩
    · apply protect_absent hk (by rcases hd with rfl | rfl <;> omega) (a := 0)
        (Mode.valid_slots (Word.mode_valid _))
      intro v wins q hf
      rw [softmax_slot hg hd (a := 0) (by decide),quotient (i+1) hk,remainder (i+1) hk] at hf
      rcases hd with rfl | rfl
      · obtain ⟨_,rfl⟩ := hf
        change n < i+1+1
        omega
      · obtain ⟨_,_,rfl⟩ := hf
        change n < i+1+1
        omega

private theorem protect_correction (hi : i < n) (hk : 0 < k) (hg : g < 2) (ht : t/128 = 2) :
    Protected n k t ⟨i+1,k,if g = 0 then 4038 else 4398⟩ (.mb (144+8*g)) (i+1) := by
  by_cases hn : i+1 < n
  · refine protect_seat (a := 0) (Mode.valid_slots (Word.mode_valid _)) (.via
      (mma_before_result hn (j := 1) (by decide) (by omega) hg) (Nat.lt_succ_self _)
      (sum_seat hg (a := 128+t%128) (by omega)) (.here ?_))
    rw [Nat.add_mul,Nat.one_mul,correction_slot hg hk (Nat.le_refl _)]
    change 256+t%128 = t ∧ Point.Lt _ _
    refine ⟨by omega,?_⟩
    obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
    all_goals simp [Point.Lt]
  · apply protect_absent hk (by omega) (a := 0) (Mode.valid_slots (Word.mode_valid _))
    intro v wins q hf
    rw [result_slot hg] at hf
    obtain ⟨_,_,rfl⟩ := hf
    change n < i+1+1
    omega

end Protection

section Roles

variable {t b pc : Nat} {wins : Bool} {s : Site}

private theorem mma_chains (hk : 0 < k) (hi : i < n) (ht : t/32 = 12) (hb : 80 ≤ b ∧ b < 160)
    (hj : Site.stage k j pc 753 989) (hl : Site.mma k i j wins pc = some s) :
    (∀ {m a}, s.sends = some (.mb b,m+1,a) → Reuse n k (.mb b) (m+1) a) ∧
    (∀ {m}, s.returns = some (.mb b,m) → Protected n k t ⟨i+1,j,pc⟩ (.mb b) m) := by
  simp only [Site.mma] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.stage] at hj
  all_goals
    constructor
    · intro m a hs
      simp [Site.sends] at hs
      all_goals
        obtain ⟨rfl,he,rfl⟩ := hs
        first
        | exact reuse_result (g := 0) (by omega) hk (by decide)
        | exact reuse_result (g := 1) (by omega) hk (by decide)
        | omega
        | unfold Site.ring at hb; omega
        | have hb' := key_lt hi (by omega : j < k)
          first
          | exact reuse_score (g := 0) hk (by omega) (by decide)
          | exact reuse_score (g := 1) hk (by omega) (by decide)
    · intro m hs
      simp [Site.returns] at hs
      all_goals
        obtain ⟨rfl,rfl⟩ := hs
        first
        | omega
        | unfold Site.ring at hb; omega
        | apply protect_mma (g := 0) (d := 96) hi _ _ (by decide) (.inl rfl) ht
        | apply protect_mma (g := 1) (d := 96) hi _ _ (by decide) (.inl rfl) ht
        | apply protect_mma (g := 0) (d := 112) hi _ _ (by decide) (.inr rfl) ht
        | apply protect_mma (g := 1) (d := 112) hi _ _ (by decide) (.inr rfl) ht
        all_goals first | omega | (intro; decide)

private theorem softmax_chains (hk : 0 < k) (hi : i < n) (ht : t < 256) (hb : 80 ≤ b ∧ b < 160)
    (hj : Site.stage k j pc 2531 3449) (hl : Site.softmax k i j t wins pc = some s) :
    (∀ {m a}, s.sends = some (.mb b,m+1,a) → Reuse n k (.mb b) (m+1) a) ∧
    (∀ {m}, s.returns = some (.mb b,m) → Protected n k t ⟨i+1,j,pc⟩ (.mb b) m) := by
  have hg : t/128 < 2 := by omega
  simp only [Site.softmax] at hl
  split at hl <;> first | (split at hl <;> cases hl) | cases hl
  all_goals simp [Site.stage] at hj
  all_goals
    constructor
    · intro m a hs
      simp [Site.sends] at hs
      all_goals
        obtain ⟨rfl,he,rfl⟩ := hs
        rw [← he]
        first
        | exact reuse_softmax hi (by omega) (by omega) hg (.inl rfl) (by simp; omega)
        | exact reuse_softmax hi (by omega) (by omega) hg (.inr rfl) (by simp; omega)
    · intro m hs
      simp [Site.returns] at hs
      all_goals
        obtain ⟨rfl,rfl⟩ := hs
        first
        | omega
        | simpa [show j = 0 by omega] using protect_softmax hi (k := k) (t := t) (j := j) (by omega) hg rfl
        | simpa [show j ≠ 0 by omega] using protect_softmax hi (k := k) (t := t) (j := j) (by omega) hg rfl

private theorem correction_chains_score (hk : 0 < k) (hi : i < n) (ht : t/128 = 2)
    (hb : 80 ≤ b ∧ b < 160) (hj : Site.stage k j pc 3562 4019)
    (hl : Site.correction k i j t pc = some s) :
    (∀ {m a}, s.sends = some (.mb b,m+1,a) → Reuse n k (.mb b) (m+1) a) ∧
    (∀ {m}, s.returns = some (.mb b,m) → Protected n k t ⟨i+1,j,pc⟩ (.mb b) m) := by
  simp only [Site.correction] at hl
  split at hl <;> cases hl
  all_goals simp [Site.stage] at hj
  all_goals
    constructor
    · intro m a hs
      simp [Site.sends] at hs
      all_goals
        obtain ⟨rfl,he,rfl⟩ := hs
        first
        | omega
        | rw [← he]
          first
          | exact reuse_correction (g := 0) hi (by omega) (by omega) (by decide) (by omega)
          | exact reuse_correction (g := 1) hi (by omega) (by omega) (by decide) (by omega)
    · intro m hs
      simp [Site.returns] at hs
      all_goals
        obtain ⟨rfl,rfl⟩ := hs
        first
        | omega
        | subst j
          first
          | exact protect_correction (g := 0) hi hk (by decide) ht
          | exact protect_correction (g := 1) hi hk (by decide) ht

end Roles

theorem score_chains {n k t b : Nat} {wins : Bool} {p : Point} {s : Site}
    (hk : 0 < k) (ht : t < 512) (hl : siteAt n k t wins p = some s) (hb : 80 ≤ b ∧ b < 160) :
    (∀ {m j}, s.sends = some (.mb b,m+1,j) → Reuse n k (.mb b) (m+1) j) ∧
    (∀ {m}, s.returns = some (.mb b,m) → Protected n k t p (.mb b) m) := by
  obtain ⟨_|i,j,pc⟩ := p
  all_goals simp only [siteAt,Nat.succ_ne_zero,ite_true,ite_false,Nat.succ_sub_one] at hl
  all_goals split at hl <;> try contradiction
  all_goals try (simp only [Site.tile] at hl; split_ifs at hl)
  all_goals try solve
    | exact softmax_chains hk (by omega) (by assumption) hb (by assumption) hl
    | exact correction_chains_score hk (by omega) (by omega) hb (by assumption) hl
    | exact mma_chains hk (by omega) (by omega) hb (by assumption) hl
  all_goals
    first
    | simp only [Site.entry] at hl
    | simp only [Site.loader] at hl
    | simp only [Site.epilogue] at hl
    | split at hl <;> try contradiction
      simp only [Site.drain] at hl
    split at hl <;> first | (split at hl <;> cases hl) | cases hl
    all_goals
      constructor
      · intro m a hs
        simp [Site.sends,Site.ring] at hs
        all_goals omega
      · intro m hs
        simp [Site.returns,Site.ring] at hs
        all_goals omega

end Lachesis.FA4.Protocol
