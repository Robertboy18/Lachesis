import Proofs.Kit.Phased

/-!
# One CTA word at a whole-record boundary

A waiting warp has all its lanes at the instruction and one raw count. The
decision uses only the model's weights and BarState.arrive, including the
fallback to the old state on an incompatible count. An omitted count (0)
and an explicit CTA-sized count have equal targets but different names.
-/

namespace Lachesis.Realizable.Batch

open Front

/-- Any warp the launch holds weighs exactly 32, including a short
last warp. The order here is by lane index. -/
theorem warp {ℓ : KLaunch} {d : KDecoded} {c q : Nat} (live : 32 * q < ℓ.nthreads) :
    ((List.range (min 32 (ℓ.nthreads - 32 * q))).map
      fun j => weight (ℓ.env d c (32 * q + j))).sum = 32 := by
  let k := min 32 (ℓ.nthreads - 32 * q)
  have hp : 0 < k := by unfold k; omega
  have h (j : Nat) (hj : j < k) :
      weight (ℓ.env d c (32 * q + j)) = if j = 0 then 33 - k else 1 := by
    have hlt : j < 32 := by unfold k at hj; omega
    have hl : 32 * q + j < (KLaunch.line 1 ℓ.nthreads 0 [] []).nthreads := by
      have hn : (KLaunch.line 1 ℓ.nthreads 0 [] []).nthreads = ℓ.nthreads := by
        simp [KLaunch.nthreads,KLaunch.line]
      rw [hn]
      unfold k at hj
      omega
    have hw := KLaunch.line_weight (d := d) c ⟨_,hl⟩
    have hd : (32 * q + j) / 32 * 32 = 32 * q := by omega
    have hm : (32 * q + j) % 32 = j := by omega
    rw [hd,hm] at hw
    unfold k
    rw [← hw]
    simp only [weight, Env.peers, Env.lane, KLaunch.env, Front.threadEnv, KLaunch.line, KLaunch.nthreads,
      PTX.vol, Nat.mul_one]
    rfl
  obtain ⟨n,hn⟩ : ∃ n, k = n + 1 := ⟨k - 1,by omega⟩
  have hn' : n < 32 := by unfold k at hn; omega
  have eq : (List.range k).map (fun j => weight (ℓ.env d c (32 * q + j))) =
      (List.range k).map (fun j => if j = 0 then 33 - k else 1) :=
    List.map_congr_left fun j hj => h j (List.mem_range.mp hj)
  rw [eq,hn,List.range_succ_eq_map]
  simp [Function.comp_def]
  omega

/-- k = 0 names the implicit size. -/
def target (cta k : Nat) := if k = 0 then cta else k

/-- One lane carrying its warp's count and its own weight. -/
def join (cta : Nat) (s : BarState) (a : Nat × Nat) : BarState :=
  (s.arrive a.1 (target cta a.1) a.2).getD s

theorem write_eq (cta : Nat) (s : BarState) (k w : Nat) :
    ((Upd.bar k (target cta k) w).eval (.bar s)).getD (.bar s) = .bar (join cta s (k,w)) := by
  simp only [join,Upd.eval]
  cases s.arrive k (target cta k) w <;> rfl

/-- Every arrival in the list joins phase p, the operand of its wait. -/
def same (cta p : Nat) : BarState → List (Nat × Nat) → Prop
  | _, [] => True
  | s, a :: as => s.phase = p ∧ same cta p (join cta s a) as

def credit (k : Nat) (ls : List (Nat × Nat)) : Nat :=
  (ls.map fun a => if a.1 = k then a.2 else 0).sum

variable {cta : Nat} {s : BarState} {ls : List (Nat × Nat)}

/-- Even an incompatible arrival cannot change the phase if no eligible
count has enough weight. -/
theorem short (pos : ∀ a ∈ ls, 0 < a.2)
    (small : ∀ k, s.arrived = 0 ∨ s.count = k → s.arrived + credit k ls < target cta k) :
    same cta s.phase s ls ∧ (ls.foldl (join cta) s).phase = s.phase := by
  induction ls generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons a as ih =>
    have hp := pos a (by simp)
    have hp' : ∀ b ∈ as, 0 < b.2 := fun b hb => pos b (by simp [hb])
    simp only [credit,List.map_cons,List.sum_cons] at small
    rw [same,List.foldl_cons]
    by_cases ok : s.arrived = 0 ∨ s.count = a.1
    · have h := small a.1 ok
      simp only [ite_true] at h
      have lt : ¬target cta a.1 ≤ s.arrived + a.2 := by omega
      have he : join cta s a = ⟨s.phase,s.arrived + a.2,a.1⟩ := by
        simp [join,BarState.arrive,ok,lt]
      rw [he]
      have hn := ih (s := ⟨s.phase,s.arrived + a.2,a.1⟩) hp' (by
        intro k hk
        change s.arrived + a.2 = 0 ∨ a.1 = k at hk
        obtain rfl : a.1 = k := by omega
        change s.arrived + a.2 + credit _ _ < _
        simpa [credit,Nat.add_assoc] using h)
      exact ⟨⟨rfl,hn.1⟩,hn.2⟩
    · rw [show join cta s a = s by simp [join,BarState.arrive,ok]]
      have hn := ih (s := s) hp' (by
        intro k hk
        have ne : a.1 ≠ k := by omega
        simpa [credit,ne] using small k hk)
      exact ⟨⟨rfl,hn.1⟩,hn.2⟩

/-- Exactly enough credit, one count. The final lane closes the phase. -/
theorem exact_fill {k : Nat} (ok : s.arrived = 0 ∨ s.count = k)
    (pos : ∀ a ∈ ls, a.1 = k ∧ 0 < a.2) (lt : s.arrived < target cta k)
    (enough : s.arrived + credit k ls = target cta k) :
    same cta s.phase s ls ∧ ls.foldl (join cta) s = ⟨s.phase+1,0,0⟩ := by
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
    have he : join cta s a = ⟨s.phase,s.arrived + a.2,k⟩ := by
      simp [join,BarState.arrive,ha,ok,not_le.mpr hn]
    rw [he]
    have hh := ih (s := ⟨s.phase,s.arrived + a.2,k⟩) (.inr rfl) hp' hn h
    exact ⟨⟨rfl,hh.1⟩,hh.2⟩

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
    (hs : s.arrived % 32 = 0) (hopen : s.arrived < target cta s.count)
    (raw : ∀ q ∈ xs, target cta (key q) % 32 = 0)
    (pos : ∀ q ∈ xs, ∀ w ∈ weights q, 0 < w)
    (hv : ∀ q ∈ xs, (weights q).sum = 32) :
    (∃ ys : List Q, ys.Sublist xs ∧ ys ≠ [] ∧ same cta s.phase s (lanes key weights ys) ∧
      (lanes key weights ys).foldl (join cta) s = ⟨s.phase+1,0,0⟩) ∨
    (same cta s.phase s (lanes key weights xs) ∧
      ((lanes key weights xs).foldl (join cta) s).phase = s.phase) := by
  by_cases small : ∀ k, s.arrived = 0 ∨ s.count = k →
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
    rcases hk with h | rfl
    · unfold target; split <;> omega
    · exact hopen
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

#print axioms warp
#print axioms schedule

end Lachesis.Realizable.Batch
