import Model.Syntax

/-!
# The router's packed keys

Each 64-bit key holds a sortable score in its high word and the
complement of a 16-bit index in its low word. The warp first maximizes
the high word, then maximizes the low word among lanes with that high
word. The two maxima therefore come from a single key.

These bounds use no property of a computed floating-point score.
Padding lanes always offer the key for negative infinity, even after
replacement. Lane 8 wins any tie among those lanes. Its group can win
over negative NaNs, so a bound of seven on the group index would need a
premise on the scores.
-/

namespace Lachesis.Router.Key

variable {x y b : Nat} {q : Fin 32}

theorem max_eq {w : Nat} (hx : x < 2^w) (hy : y < 2^w) :
    AluOp.apply (.max w false) [x,y] = max x y := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, decide_eq_true_eq, Int.ofNat_lt]
  split <;> omega

theorem min_eq {w : Nat} (hx : x < 2^w) (hy : y < 2^w) :
    AluOp.apply (.min w false) [x,y] = min x y := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, decide_eq_true_eq, Int.ofNat_lt]
  split <;> omega

private theorem fold_max (xs : List Nat) (x : Nat) (hw : ∀ y ∈ x :: xs, y < 2^32) :
    let m := xs.foldl (fun a y => AluOp.apply (.max 32 false) [a,y]) x
    m ∈ x :: xs ∧ ∀ y ∈ x :: xs, y ≤ m := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    have hx := hw x (.head _)
    have hy := hw y (.tail _ (.head _))
    simp only [List.foldl_cons, max_eq hx hy]
    obtain ⟨hm, hle⟩ := ih (max x y) (List.forall_mem_cons.mpr
      ⟨max_lt hx hy, fun n hn => hw n (.tail _ (.tail _ hn))⟩)
    have hl := hle (max x y) (.head _)
    refine ⟨?_,List.forall_mem_cons.mpr ⟨(le_max_left _ _).trans hl,
      List.forall_mem_cons.mpr ⟨(le_max_right _ _).trans hl,fun n hn => hle n (.tail _ hn)⟩⟩⟩
    rcases List.mem_cons.mp hm with h|h
    · rw [h]
      rcases max_choice x y with e|e <;> simp [e]
    · exact .tail _ (.tail _ h)

/-- The fold starts from the maximum's identity, 0 (`reduxOf`), which a word's first offer replaces. -/
private theorem fold_zero (hx : x < 2^32) : AluOp.apply (.max 32 false) [0,x] = x := by
  rw [max_eq (Nat.two_pow_pos 32) hx]
  exact max_eq_right (Nat.zero_le x)

/-- The model's unsigned maximum is supplied by one of the participating lanes. -/
theorem redux_max {ins : Offers} (h : ∀ q, ∃ o, ins q = some o ∧ o.arg < 2^32) :
    (∃ q o, ins q = some o ∧ o.arg = reduxOf (.max 32 false) 0 ins) ∧
    ∀ q o, ins q = some o → o.arg ≤ reduxOf (.max 32 false) 0 ins := by
  let xs := (List.finRange 32).filterMap fun q => (ins q).map (·.arg)
  have mem (n : Nat) : n ∈ xs ↔ ∃ q o, ins q = some o ∧ o.arg = n := by
    simp only [xs, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  have hw : ∀ n ∈ xs, n < 2^32 := by
    intro n hn
    obtain ⟨q,o,ho,rfl⟩ := (mem n).mp hn
    obtain ⟨o',ho',h'⟩ := h q
    rw [ho] at ho'
    cases ho'
    exact h'
  obtain ⟨o,ho,_⟩ := h 0
  have hm := (mem o.arg).mpr ⟨0,o,ho,rfl⟩
  unfold reduxOf
  unfold xs at hw hm mem
  generalize hx : (List.finRange 32).filterMap (fun q => (ins q).map (·.arg)) = ls at *
  cases ls with
  | nil => contradiction
  | cons x ys =>
    simp only [List.foldl_cons, fold_zero (hw x (.head _))]
    obtain ⟨hmx,hle⟩ := fold_max ys x hw
    exact ⟨(mem _).mp hmx,fun q p hp => hle _ ((mem _).mpr ⟨q,p,hp,rfl⟩)⟩

/-- The high reduction is a word even for a prefix with missing lanes. -/
theorem redux_lt {ins : Offers} (h : ∀ q o, ins q = some o → o.arg < 2^32) :
    reduxOf (.max 32 false) 0 ins < 2^32 := by
  let xs := (List.finRange 32).filterMap fun q => (ins q).map (·.arg)
  have hw : ∀ n ∈ xs, n < 2^32 := by
    intro n hn
    obtain ⟨q,_,ho⟩ := List.mem_filterMap.mp hn
    obtain ⟨o,he,rfl⟩ := Option.map_eq_some_iff.mp ho
    exact h q o he
  unfold reduxOf
  unfold xs at hw
  generalize hx : (List.finRange 32).filterMap (fun q => (ins q).map (·.arg)) = ls at *
  cases ls with
  | nil => decide
  | cons x ys =>
    simp only [List.foldl_cons, fold_zero (hw x (.head _))]
    exact hw _ (fold_max ys x hw).1

/-- High and low offers of one lane in two successive warp reductions.
The second uses zero for a lane whose high word lost. -/
def Offered (h l : Offers) (q : Fin 32) (x : Nat) : Prop :=
  ∃ oh ol, h q = some oh ∧ l q = some ol ∧ oh.arg = x / 2^32 ∧
    ol.arg = if oh.arg = reduxOf (.max 32 false) 0 h then x % 2^32 else 0

/-- The two reductions select the greatest whole key. Even for a winning
low word of zero there is a lane with both winning words. -/
theorem selected {h l : Offers} {P : Fin 32 → Nat → Prop}
    (hw : ∀ q x, P q x → x < 2^64) (hh : ∀ q, ∃ x, P q x ∧ Offered h l q x) :
    (∃ q x, P q x ∧ x / 2^32 = reduxOf (.max 32 false) 0 h ∧ x % 2^32 = reduxOf (.max 32 false) 0 l) ∧
    ∀ q x, Offered h l q x → x ≤ 2^32 * reduxOf (.max 32 false) 0 h + reduxOf (.max 32 false) 0 l := by
  have hhi : ∀ q, ∃ o, h q = some o ∧ o.arg < 2^32 := by
    intro q
    obtain ⟨x,hp,oh,_,ho,_,hs,_⟩ := hh q
    have := hw q x hp
    exact ⟨oh,ho,by omega⟩
  have hlo : ∀ q, ∃ o, l q = some o ∧ o.arg < 2^32 := by
    intro q
    obtain ⟨x,_,_,ol,_,ho,_,hs⟩ := hh q
    exact ⟨ol,ho,by split at hs <;> omega⟩
  obtain ⟨⟨a,m,hm,hmx⟩,he⟩ := redux_max hhi
  obtain ⟨⟨b,n,hn,hnx⟩,le⟩ := redux_max hlo
  constructor
  · by_cases hz : n.arg = 0
    · obtain ⟨x,hp,oh,ol,ho,hl,hs,ht⟩ := hh a
      rw [hm] at ho
      cases ho
      rw [ite_eq_left hmx] at ht
      have := le a ol hl
      exact ⟨a,x,hp,hs.symm.trans hmx,by omega⟩
    · obtain ⟨x,hp,oh,ol,ho,hl,hs,ht⟩ := hh b
      rw [hn] at hl
      cases hl
      split at ht
      · exact ⟨b,x,hp,hs.symm.trans (by assumption),ht.symm.trans hnx⟩
      contradiction
  · rintro q x ⟨oh,ol,ho,hl,hs,ht⟩
    have := he q oh ho
    have := le q ol hl
    split at ht <;> omega

/-- A 64-bit key whose decoded index is at most b. -/
def Good (b x : Nat) : Prop := x < 2^64 ∧ 65535 - b ≤ x % 2^32 ∧ x % 2^32 ≤ 65535

/-- A group key keeps its lane's index. Padding lanes keep their score
when replaced, since the replacement score is itself negative infinity. -/
def Group (q : Fin 32) (x : Nat) : Prop :=
  x < 2^64 ∧ x % 2^32 = 65535 - q.val ∧ (8 ≤ q.val → x / 2^32 = 8388607)

theorem expert_range {h l : Offers} (hh : ∀ q, ∃ x, Good b x ∧ Offered h l q x) :
    65535 - b ≤ reduxOf (.max 32 false) 0 l ∧ reduxOf (.max 32 false) 0 l ≤ 65535 := by
  obtain ⟨⟨q,x,hx,_,he⟩,_⟩ := selected (P := fun _ => Good b) (fun _ _ hx => hx.1) hh
  exact he ▸ hx.2

theorem group_range {h l : Offers} (hh : ∀ q, ∃ x, Group q x ∧ Offered h l q x) :
    65535 - 8 ≤ reduxOf (.max 32 false) 0 l ∧ reduxOf (.max 32 false) 0 l ≤ 65535 := by
  obtain ⟨⟨q,x,⟨_,hx,hpad⟩,hi,lo⟩,le⟩ := selected (P := Group) (fun _ _ hx => hx.1) hh
  by_cases hq : 8 ≤ q.val
  · obtain ⟨y,⟨_,hy,hz⟩,yo⟩ := hh 8
    have hp := hpad hq
    have := le _ _ yo
    have := hz (by decide)
    change y % 2^32 = 65535 - 8 at hy
    omega
  · omega

/-! ## Encoding, splitting and extracting indices -/

/-- The score word computed by the router's signed comparison and XOR.
The comparison uses the bits of the score, including any NaN payload. -/
def score (s : Nat) : Nat :=
  AluOp.apply (.xor 32) [AluOp.apply .selp [2147483648,4294967295,
    AluOp.apply (.setp .gt 32 true) [s,4294967295]],s]

/-- The widened high and low words joined by the router. -/
def pack (h l : Nat) : Nat :=
  AluOp.apply (.or 64) [AluOp.apply (.shl 64) [AluOp.apply (.cvt 64 32 false) [h],32],
    AluOp.apply (.cvt 64 32 false) [l]]

/-- The router replaces a winning group or an exhausted expert list
with the key for negative infinity and an index from the same lane. -/
def reset (l : Nat) : Nat :=
  AluOp.apply (.or 64) [AluOp.apply (.cvt 64 32 false) [l],36028792723996672]

theorem score_lt (s : Nat) : score s < 2^32 :=
  Nat.mod_lt _ (Nat.two_pow_pos 32)

theorem score_neg_inf : score 4286578688 = 8388607 := by decide +kernel

theorem pack_eq (h l : Nat) : pack h l = 2^32 * (h % 2^32) + l % 2^32 := by
  have wide (z : Nat) : AluOp.apply (.cvt 64 32 false) [z] = z % 2^32 := by
    change z % 2^32 % 2^64 = z % 2^32
    omega
  have shift : AluOp.apply (.shl 64) [h % 2^32,32] = 2^32 * (h % 2^32) := by
    change ((h % 2^32) <<< 32) % 2^64 = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    omega
  rw [pack, wide, wide, shift, AluOp.apply,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt l (Nat.two_pow_pos 32))]
  omega

theorem reset_eq (l : Nat) : reset l = 2^32 * 8388607 + l % 2^32 := by
  have e : reset l = pack 8388607 l := by
    unfold reset pack
    rw [AluOp.apply, Nat.or_comm]
    rfl
  exact e.trans (pack_eq _ _)

theorem xor_width {n : Nat} (hw : x < 2^n) : x ^^^ (2^n - 1) = 2^n - (x+1) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ hw]
  by_cases hi : i < n
  · simp [hi]
  · have hh := Nat.testBit_lt_two_pow
      (hw.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hi)))
    simp [hi,hh]

theorem xor_index (hx : x ≤ 65535) :
    AluOp.apply (.xor 32) [x,65535] = 65535 - x := by
  change (x ^^^ (2^16 - 1)) % 2^32 = _
  rw [xor_width (by omega)]
  omega

private theorem mask (x : Nat) : AluOp.apply (.and 32) [x,65535] = x % 65536 := by
  change (x &&& (2^16 - 1)) % 2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem and_index (hx : x ≤ 65535) : AluOp.apply (.and 32) [x,65535] = x := by
  rw [mask]
  omega

theorem not_index (hx : x ≤ 65535) :
    AluOp.apply (.and 32) [AluOp.apply (.not 32) [x],65535] = 65535 - x := by
  rw [mask, AluOp.apply]
  omega

theorem high (hx : x < 2^64) : bits x 32 32 = x / 2^32 := by
  unfold bits
  omega

theorem low (x : Nat) : AluOp.apply (.cvt 32 64 false) [x] = x % 2^32 := by
  change x % 2^64 % 2^32 = _
  omega

theorem keep (hx : x < 2^32) (hy : y < 2^32) (v : Nat) :
    AluOp.apply .selp [v,0,AluOp.apply (.setp .eq 32 false) [x,y]] =
    if y = x then v else 0 := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, beq_iff_eq, Int.ofNat_inj]
  split <;> simp_all [eq_comm]

/-- The first pair of reductions uses the score and complemented index directly. -/
theorem pack_offered {h l : Offers} {p r : Nat}
    (hw : reduxOf (.max 32 false) 0 h < 2^32) (hx : x < 2^32) (hy : y < 2^32)
    (hh : h q = some ⟨p,x⟩)
    (hl : l q = some ⟨r,AluOp.apply .selp [y,0,
      AluOp.apply (.setp .eq 32 false) [reduxOf (.max 32 false) 0 h,x]]⟩) :
    Offered h l q (pack x y) := by
  rw [keep hw hx] at hl
  refine ⟨_,_,hh,hl,?_,?_⟩
  · change x = _
    rw [pack_eq]
    omega
  · have e : pack x y % 2^32 = y := by rw [pack_eq]; omega
    rw [e]

/-- Subsequent reductions split one 64-bit register using mov.b64 and cvt.u32.u64. -/
theorem split_offered {h l : Offers} {p r : Nat}
    (hw : reduxOf (.max 32 false) 0 h < 2^32) (hx : x < 2^64)
    (hh : h q = some ⟨p,bits x 32 32⟩)
    (hl : l q = some ⟨r,AluOp.apply .selp [AluOp.apply (.cvt 32 64 false) [x],0,
      AluOp.apply (.setp .eq 32 false) [reduxOf (.max 32 false) 0 h,bits x 32 32]]⟩) :
    Offered h l q x := by
  rw [keep hw (show bits x 32 32 < 2^32 from Nat.mod_lt _ (Nat.two_pow_pos _)),low] at hl
  exact ⟨_,_,hh,hl,high hx,rfl⟩

/-- Repacking both maxima gives the largest offered key. -/
theorem selected_pack {h l : Offers} {P : Fin 32 → Nat → Prop}
    (hw : ∀ q x, P q x → x < 2^64) (hh : ∀ q, ∃ x, P q x ∧ Offered h l q x) :
    let m := pack (reduxOf (.max 32 false) 0 h) (reduxOf (.max 32 false) 0 l)
    (∃ q, P q m) ∧ ∀ q x, Offered h l q x → x ≤ m := by
  obtain ⟨⟨q,x,hp,hi,lo⟩,hle⟩ := selected hw hh
  have := hw q x hp
  dsimp
  rw [pack_eq, ← hi, ← lo]
  refine ⟨⟨q,?_⟩,fun a y hy => ?_⟩
  · convert hp using 1
    omega
  · have := hle a y hy
    omega

/-! ## Preserving the key ranges -/

theorem Good.pack (h : Nat) (hx : x ≤ b) :
    Good b (pack h (AluOp.apply (.and 32) [AluOp.apply (.not 32) [x],65535])) := by
  rw [pack_eq, mask, AluOp.apply]
  unfold Good
  omega

theorem Good.reset (hx : x ≤ b) :
    Good b (reset (AluOp.apply (.and 32) [AluOp.apply (.not 32) [x],65535])) := by
  rw [reset_eq, mask, AluOp.apply]
  unfold Good
  omega

theorem Group.pack {s : Nat} (hp : 8 ≤ q.val → s = 4286578688) :
    Group q (pack (score s) (AluOp.apply (.xor 32) [q.val,65535])) := by
  rw [pack_eq, xor_index (by omega)]
  refine ⟨by omega,by omega,fun h => ?_⟩
  rw [hp h, score_neg_inf]
  omega

theorem Group.reset (q : Fin 32) :
    Group q (reset (AluOp.apply (.xor 32) [q.val,65535])) := by
  rw [reset_eq, xor_index (by omega)]
  unfold Group
  omega

theorem Good.min (hx : Good b x) (hy : Good b y) :
    Good b (AluOp.apply (.min 64 false) [x,y]) := by
  rw [min_eq hx.1 hy.1]
  rcases min_choice x y with e|e <;> rwa [e]

theorem Good.max (hx : Good b x) (hy : Good b y) :
    Good b (AluOp.apply (.max 64 false) [x,y]) := by
  rw [max_eq hx.1 hy.1]
  rcases max_choice x y with e|e <;> rwa [e]

theorem Good.selp {p : Nat} (hx : Good b x) (hy : Good b y) :
    Good b (AluOp.apply .selp [x,y,p]) := by
  rw [AluOp.apply]
  split <;> assumption

theorem Group.selp {p : Nat} (hx : Group q x) (hy : Group q y) :
    Group q (AluOp.apply .selp [x,y,p]) := by
  rw [AluOp.apply]
  split <;> assumption

#print axioms group_range
#print axioms expert_range

end Lachesis.Router.Key
