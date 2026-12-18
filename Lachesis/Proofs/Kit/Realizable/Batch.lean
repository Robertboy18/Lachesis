import Proofs.Kit.Phased

/-!
# One CTA word at a whole-record boundary

A waiting warp has all its lanes at the instruction and one raw count. The
decision uses only the model's weights and BarState.arrive, including the
fallback to the old state on an incompatible count. An omitted count (0)
and an explicit CTA-sized count have equal targets but different names.
-/

namespace Lachesis.Realizable.Batch

/-- k = 0 names the implicit size. -/
def target (cta k : Nat) := if k = 0 then cta else k

/-- One lane carrying its warp's count and its own weight. -/
def join (cta : Nat) (s : BarState) (a : Nat × Nat) : BarState :=
  (s.arrive (a.1, none) 0 (target cta a.1) a.2).getD s

theorem write_eq (cta : Nat) (s : BarState) (k w : Nat) :
    ((Upd.bar (k, none) 0 (target cta k) w).eval (.bar s)).getD (.bar s) = .bar (join cta s (k,w)) := by
  simp only [join,Upd.eval]
  cases s.arrive (k, none) 0 (target cta k) w <;> rfl

/-- Every arrival in the list joins phase p, the operand of its wait. -/
def same (cta p : Nat) : BarState → List (Nat × Nat) → Prop
  | _, [] => True
  | s, a :: as => s.phase = p ∧ same cta p (join cta s a) as

def credit (k : Nat) (ls : List (Nat × Nat)) : Nat :=
  (ls.map fun a => if a.1 = k then a.2 else 0).sum

variable {cta k : Nat} {s : BarState} {ls : List (Nat × Nat)}

/-- Even an incompatible arrival cannot change the phase if no eligible
count has enough weight. -/
theorem short (pos : ∀ a ∈ ls, 0 < a.2)
    (small : ∀ k, s.arrived = 0 ∨ s.form = (k, none) → s.arrived + credit k ls < target cta k) :
    same cta s.phase s ls ∧ (ls.foldl (join cta) s).phase = s.phase := by
  induction ls generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons a as ih =>
    have hp := pos a (by simp)
    have hp' : ∀ b ∈ as, 0 < b.2 := fun b hb => pos b (by simp [hb])
    simp only [credit,List.map_cons,List.sum_cons] at small
    rw [same,List.foldl_cons]
    by_cases ok : s.arrived = 0 ∨ s.form = (a.1, none)
    · have h := small a.1 ok
      simp only [ite_true] at h
      have lt : ¬target cta a.1 ≤ s.arrived + a.2 := by omega
      have he : join cta s a = ⟨s.done,s.arrived + a.2,(a.1, none),0⟩ := by
        simp [join,BarState.arrive,ok,lt]
      rw [he]
      have hn := ih (s := ⟨s.done,s.arrived + a.2,(a.1, none),0⟩) hp' (by
        intro k hk
        change s.arrived + a.2 = 0 ∨ (a.1, none) = (k, none) at hk
        obtain rfl : a.1 = k := hk.elim (fun _ => by omega) (fun h => congrArg Prod.fst h)
        change s.arrived + a.2 + credit _ _ < _
        simpa [credit,Nat.add_assoc] using h)
      exact ⟨⟨rfl,hn.1⟩,hn.2⟩
    · rw [show join cta s a = s by simp [join,BarState.arrive,ok]]
      have hn := ih (s := s) hp' (by
        intro k hk
        have ne : a.1 ≠ k := by rintro rfl; exact ok hk
        simpa [credit,ne] using small k hk)
      exact ⟨⟨rfl,hn.1⟩,hn.2⟩

/-- Exactly enough credit, one count. The final lane closes the phase. -/
theorem exact_fill {k : Nat} (ok : s.arrived = 0 ∨ s.form = (k, none))
    (pos : ∀ a ∈ ls, a.1 = k ∧ 0 < a.2) (lt : s.arrived < target cta k)
    (enough : s.arrived + credit k ls = target cta k) :
    same cta s.phase s ls ∧ ls.foldl (join cta) s = ⟨s.done ++ [0],0,(0, none),0⟩ := by
  induction ls generalizing s with
  | nil => simp [credit] at enough; omega
  | cons a as ih =>
    have ⟨ha,hp⟩ := pos a (by simp)
    have hp' : ∀ b ∈ as, b.1 = k ∧ 0 < b.2 := fun b hb => pos b (by simp [hb])
    have h : s.arrived + a.2 + credit k as = target cta k := by
      simpa [credit,ha,Nat.add_assoc] using enough
    rw [same,List.foldl_cons]
    by_cases nil : as = []
    · subst as
      simp [credit] at h
      simp [join,BarState.arrive,ha,ok,same,h]
    have ht : 0 < credit k as := by
      cases as with
      | nil => contradiction
      | cons b bs =>
        have ⟨hb,hb'⟩ := hp' b (by simp)
        simp [credit,hb]
        omega
    have hn : s.arrived + a.2 < target cta k := by omega
    have he : join cta s a = ⟨s.done,s.arrived + a.2,(k, none),0⟩ := by
      simp [join,BarState.arrive,ha,ok,not_le.mpr hn]
    rw [he]
    have hh := ih (s := ⟨s.done,s.arrived + a.2,(k, none),0⟩) (.inr rfl) hp' hn h
    exact ⟨⟨rfl,hh.1⟩,hh.2⟩

/-- All lanes name a count incompatible with the current phase. -/
private theorem unchanged (incompatible : ¬ (s.arrived = 0 ∨ s.form = (k, none)))
    (keys : ∀ a ∈ ls, a.1 = k) : ls.foldl (join cta) s = s := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨ha,h⟩ := List.forall_mem_cons.mp keys
    have he : join cta s a = s := by simp [join,BarState.arrive,ha,incompatible]
    rw [List.foldl_cons,he,ih h]

/-- The arrivals all add to the same open phase. -/
private theorem unfilled (ok : s.arrived = 0 ∨ s.form = (k, none))
    (keys : ∀ a ∈ ls, a.1 = k) (lt : s.arrived + credit k ls < target cta k) :
    let z := ls.foldl (join cta) s
    z.arrived = s.arrived + credit k ls ∧ (z.arrived = 0 ∨ z.form = (k, none)) := by
  induction ls generalizing s with
  | nil => exact ⟨rfl,ok⟩
  | cons a ls ih =>
    obtain ⟨ha,keys⟩ := List.forall_mem_cons.mp keys
    have sum : credit k (a :: ls) = a.2 + credit k ls := by simp [credit,ha]
    rw [sum] at lt
    have he : join cta s a = ⟨s.done,s.arrived + a.2,(k, none),0⟩ := by
      have h : ¬target cta k ≤ s.arrived + a.2 := by omega
      simp [join,BarState.arrive,ha,ok,h]
    rw [List.foldl_cons,he,sum,← Nat.add_assoc]
    exact ih (.inr rfl) keys (by simpa only [Nat.add_assoc] using lt)

/-- A warp arriving without a wait either completes the phase or
leaves room for at least one more warp. If the count disagrees,
every arrival leaves the word unchanged. -/
theorem warp_credit (aligned : s.arrived % 32 = 0)
    (openPhase : s.arrived = 0 ∨ s.arrived < target cta s.form.1)
    (raw : 0 < k ∧ k % 32 = 0) (keys : ∀ a ∈ ls, a.1 = k ∧ 0 < a.2)
    (sum : credit k ls = 32) :
    let z := ls.foldl (join cta) s
    z.arrived % 32 = 0 ∧ (z.arrived = 0 ∨ z.arrived < target cta z.form.1) := by
  dsimp only
  have count := fun a ha => (keys a ha).1
  by_cases ok : s.arrived = 0 ∨ s.form = (k, none)
  · have hk : target cta k = k := ite_eq_right (Nat.ne_of_gt raw.1)
    have ht : s.arrived < target cta k := by
      rcases ok with h | h
      · rw [h,hk]; exact raw.1
      · simp only [h] at openPhase; omega
    have le : s.arrived + credit k ls ≤ target cta k := by omega
    rcases le.eq_or_lt with h | h
    · rw [(exact_fill ok keys ht h).2]
      exact ⟨rfl,.inl rfl⟩
    · obtain ⟨he,zero | hc⟩ := unfilled ok count h
      · exact ⟨by rw [zero],.inl zero⟩
      · rw [he,hc]
        exact ⟨by omega,.inr h⟩
  · rw [unchanged ok count]
    exact ⟨aligned,openPhase⟩

variable {Q : Type} (key : Q → Nat) (weights : Q → List Nat)

/-- The lanes in a list of warps, each whole and consecutive. -/
def lanes (xs : List Q) := xs.flatMap fun q => (weights q).map fun w => (key q,w)

theorem count (xs : List Q) (hv : ∀ q ∈ xs, (weights q).sum = 32) (k : Nat) :
    credit k (lanes key weights xs) = (xs.filter (fun q => key q = k)).length * 32 := by
  induction xs with
  | nil => rfl
  | cons q xs ih =>
    have h := ih fun u hu => hv u (by simp [hu])
    have hv' := hv q (by simp)
    unfold credit lanes at h ⊢
    rw [List.flatMap_cons,List.map_append,List.sum_append,h,List.filter_cons]
    by_cases hk : key q = k
    · simp [hk,hv',Function.comp_def,Nat.add_mul,Nat.add_comm]
    · simp [hk,Function.comp_def]

/-- Either some nonempty sublist can finish a phase, or all arrivals
can be made, in order, without any lane's wait succeeding. -/
theorem schedule (xs : List Q) (hcta : 0 < cta)
    (hs : s.arrived % 32 = 0) (hopen : s.arrived < target cta s.form.1)
    (raw : ∀ q ∈ xs, target cta (key q) % 32 = 0)
    (pos : ∀ q ∈ xs, ∀ w ∈ weights q, 0 < w)
    (hv : ∀ q ∈ xs, (weights q).sum = 32) :
    (∃ ys : List Q, ys.Sublist xs ∧ ys ≠ [] ∧ same cta s.phase s (lanes key weights ys) ∧
      (lanes key weights ys).foldl (join cta) s = ⟨s.done ++ [0],0,(0, none),0⟩) ∨
    (same cta s.phase s (lanes key weights xs) ∧
      ((lanes key weights xs).foldl (join cta) s).phase = s.phase) := by
  by_cases small : ∀ k, s.arrived = 0 ∨ s.form = (k, none) →
      s.arrived + credit k (lanes key weights xs) < target cta k
  · right
    refine short ?_ small
    intro a ha
    simp only [lanes,List.mem_flatMap,List.mem_map] at ha
    obtain ⟨q,hq,w,hw,rfl⟩ := ha
    exact pos q hq w hw
  left
  push Not at small
  obtain ⟨k,hk,fill⟩ := small
  have lt : s.arrived < target cta k := by
    rcases hk with h | h
    · unfold target; split <;> omega
    · rw [h] at hopen; exact hopen
  rw [count key weights xs hv] at fill
  let hits := xs.filter fun q => key q = k
  have len : target cta k ≤ s.arrived + hits.length * 32 := fill
  have step : target cta k % 32 = 0 := by
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil hits (by intro h; rw [h] at len; simp at len; omega)
    obtain ⟨hm,he⟩ := List.mem_filter.mp hq
    simpa [of_decide_eq_true he] using raw q hm
  let ys := hits.take ((target cta k - s.arrived) / 32)
  have sub : ys.Sublist xs := (List.take_sublist _ _).trans List.filter_sublist
  have hy : ys.length * 32 + s.arrived = target cta k := by
    unfold ys
    rw [List.length_take]
    omega
  have he (q) (hq : q ∈ ys) : key q = k :=
    of_decide_eq_true (List.mem_filter.mp ((List.take_sublist _ hits).subset hq)).2
  refine ⟨ys,sub,by intro h; rw [h,List.length_nil] at hy; omega,exact_fill hk ?_ lt ?_⟩
  · intro a ha
    simp only [lanes,List.mem_flatMap,List.mem_map] at ha
    obtain ⟨q,hq,w,hw,rfl⟩ := ha
    exact ⟨he q hq,pos q (sub.subset hq) w hw⟩
  · rw [count key weights ys (fun q hq => hv q (sub.subset hq)) k,
      List.filter_eq_self.mpr (fun q hq => decide_eq_true (he q hq))]
    omega

#print axioms warp_credit
#print axioms schedule

end Lachesis.Realizable.Batch
