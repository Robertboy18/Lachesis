import Proofs.Kit.Realizable.TailTimeline
import Proofs.Kit.Realizable.Footprints

/-!
# Arrivals and waits at one CTA barrier word

For a whole warp arriving without a wait, the raw count is nonzero.
It agrees with the open phase or every attempt falls back to its input.
In the former case
the remaining count is a positive multiple of 32, so either the last
arrival completes this phase or the remaining count stays positive.
-/

namespace Lachesis.Realizable.Batch

open Front
open Finish (Th)

section Credit

variable {cta k : Nat} {s : BarState} {ls : List (Nat × Nat)}

/-- All lanes name a count incompatible with the current phase. -/
private theorem unchanged (incompatible : ¬ (s.arrived = 0 ∨ s.count = k))
    (keys : ∀ a ∈ ls, a.1 = k) : ls.foldl (join cta) s = s := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨ha,h⟩ := List.forall_mem_cons.mp keys
    have he : join cta s a = s := by simp [join,BarState.arrive,ha,incompatible]
    rw [List.foldl_cons,he,ih h]

/-- The arrivals all add to the same open phase. -/
private theorem unfilled (ok : s.arrived = 0 ∨ s.count = k)
    (keys : ∀ a ∈ ls, a.1 = k) (lt : s.arrived + credit k ls < target cta k) :
    let z := ls.foldl (join cta) s
    z.arrived = s.arrived + credit k ls ∧ (z.arrived = 0 ∨ z.count = k) := by
  induction ls generalizing s with
  | nil => exact ⟨rfl,ok⟩
  | cons a ls ih =>
    obtain ⟨ha,keys⟩ := List.forall_mem_cons.mp keys
    have sum : credit k (a :: ls) = a.2 + credit k ls := by simp [credit,ha]
    rw [sum] at lt
    have he : join cta s a = ⟨s.phase,s.arrived + a.2,k⟩ := by
      have h : ¬target cta k ≤ s.arrived + a.2 := by omega
      simp [join,BarState.arrive,ha,ok,h]
    rw [List.foldl_cons,he,sum,← Nat.add_assoc]
    exact ih (.inr rfl) keys (by simpa only [Nat.add_assoc] using lt)

theorem warp_credit (aligned : s.arrived % 32 = 0)
    (openPhase : s.arrived = 0 ∨ s.arrived < target cta s.count)
    (raw : 0 < k ∧ k % 32 = 0) (keys : ∀ a ∈ ls, a.1 = k ∧ 0 < a.2)
    (sum : credit k ls = 32) :
    let z := ls.foldl (join cta) s
    z.arrived % 32 = 0 ∧ (z.arrived = 0 ∨ z.arrived < target cta z.count) := by
  dsimp only
  have count := fun a ha => (keys a ha).1
  by_cases ok : s.arrived = 0 ∨ s.count = k
  · have hk : target cta k = k := ite_eq_right (Nat.ne_of_gt raw.1)
    have ht : s.arrived < target cta k := by
      rcases ok with h | h
      · rw [h,hk]; exact raw.1
      · rw [h] at openPhase; omega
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

end Credit

/-! ## Scanning the arrivals of a CTA barrier

Each arrival reads the word left by the preceding one. Its new value is
Batch.join, including an incompatible count's fallback. The line's last
stage may be supplied after all these updates if they pass the phase. -/

variable {ℓ : KLaunch} {d : KDecoded} {M : Mem} {s : BarState}
  {c : Nat} {b : Fin 16} {us : List (Th ℓ)} {k : Th ℓ → Nat} {wait : Bool}

def weightAt (ℓ : KLaunch) (d : KDecoded) (u : Th ℓ) := weight ((ℓ.prog d).env u)

def rowsAt (d : KDecoded) (c : Nat) (b : Fin 16) (k : Th ℓ → Nat)
    (wait : Bool) (u : Th ℓ) (v w : Val) :=
  barEvs (Loc.bar c b) (k u) (target (32 * ((ℓ.nthreads + 31) / 32)) (k u))
    (weightAt ℓ d u) wait v w

theorem bar_read (eq : (M (.bar c b)).2 = .bar s) : Mem.Read d M [.bar c b] (.bar s) := by
  rw [← eq]
  exact Mem.read_obj (List.mem_singleton_self _) (by rw [eq]; rfl)

/-- For every participating lane, recover the value of its own
arrival. With same-phase evidence this gives its wait's operand. -/
theorem arrivals (k : Th ℓ → Nat) (nd : us.Nodup) (eq : (M (.bar c b)).2 = .bar s)
    (d : KDecoded) :
    ∃ xs : Timeline (Th ℓ),
      let cta := 32 * ((ℓ.nthreads + 31) / 32)
      let ls := us.map fun u => (k u,weightAt ℓ d u)
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan d M (Timeline.events xs) ∧ (M.Ok → N.Ok) ∧ (∀ l, l ≠ .bar c b → N l = M l) ∧
      (N (.bar c b)).2 = .bar (ls.foldl (join cta) s) ∧
      (∀ u ∈ us, ∃ v, Timeline.column xs u = Lane.rows (rowsAt d c b k false u (.bar v) .leftover) ∧
        ∀ p, same cta p s ls → v.phase = p) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  induction us generalizing M s with
  | nil => exact ⟨[],trivial,id,fun _ _ => rfl,eq,by simp,fun _ _ => rfl⟩
  | cons u us ih =>
    let cta := 32 * ((ℓ.nthreads + 31) / 32)
    let w := weightAt ℓ d u
    let z := join cta s (k u,w)
    let N := M.put [.bar c b] (.bar z)
    let first := Timeline.atThread u (Lane.rows (rowsAt d c b k false u (.bar s) .leftover))
    have scan : Scan d M (Timeline.events first) := by
      rw [Timeline.events_at]
      exact ⟨Single.okRead (bar_read eq) rfl rfl,trivial⟩
    have adv : (Timeline.events first).foldl Effect.advance M = N := by
      rw [Timeline.events_at]
      change M.put [.bar c b] (((Upd.bar (k u) (target cta (k u)) w).eval (.bar s)).getD (.bar s)) = N
      rw [write_eq]
    have hit : (N (.bar c b)).2 = .bar z := by simp [N,Mem.put]
    obtain ⟨hu,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨xs,hs,ok,away,last,on,off⟩ := ih nd hit
    refine ⟨first ++ xs,?_⟩
    simp only [Timeline.events_append,scan_append,List.foldl_append,adv,List.map_cons,List.foldl_cons]
    refine ⟨⟨scan,hs⟩,(fun h => ok (h.put (List.nodup_singleton _) _)),?_,last,?_,?_⟩
    · intro l ne
      rw [away l ne]
      simp [N,Mem.put,ne]
    · intro t ht
      rw [Timeline.column_append,Timeline.column_at]
      rcases List.mem_cons.mp ht with he | ht
      · subst t
        rw [ite_eq_left rfl,off _ hu,List.append_nil]
        exact ⟨s,rfl,fun _ h => h.1⟩
      · obtain ⟨v,hv,hp⟩ := on t ht
        rw [ite_eq_right (show u ≠ t from fun he => hu (he.symm ▸ ht)),List.nil_append]
        exact ⟨v,hv,fun p h => hp p h.2⟩
    · intro t ht
      obtain ⟨ne,hn⟩ : t ≠ u ∧ t ∉ us := by simpa using ht
      rw [Timeline.column_append,Timeline.column_at,ite_eq_right (Ne.symm ne),off _ hn]
      rfl

/-! ## Serial schedules at one CTA word

An arriving warp needs no wait. Waiting lanes first arrive in order.
If the phase has turned, every lane sees the new state. Otherwise
every wait stalls as long as its word stays unchanged. -/

private theorem after_credit {N : Mem} {z : BarState} (hc : Cut.Credit ℓ M)
    (away : ∀ l, l ≠ .bar c b → N l = M l) (last : (N (.bar c b)).2 = .bar z)
    (good : z.arrived % 32 = 0 ∧
      (z.arrived = 0 ∨ z.arrived < target (32 * ((ℓ.nthreads + 31) / 32)) z.count)) :
    Cut.Credit ℓ N := by
  intro c' b'
  by_cases he : Loc.bar c' b' = .bar c b
  · rw [he]
    exact ⟨z,last,good⟩
  · rw [away _ he]
    exact hc _ _

def Returned (d : KDecoded) (M : Mem) (c : Nat) (b : Fin 16) (us : List (Th ℓ))
    (k : Th ℓ → Nat) (wait : Bool) : Prop :=
  ∃ xs : Timeline (Th ℓ), Scan d M (Timeline.events xs) ∧
    Cut.Credit ℓ ((Timeline.events xs).foldl Effect.advance M) ∧
    (∀ u ∈ us, ∃ v w, Timeline.column xs u = Lane.rows (rowsAt d c b k wait u v w)) ∧
    (∀ u ∉ us, Timeline.column xs u = [])

theorem arrive (nd : us.Nodup) (credit : Cut.Credit ℓ M)
    (eq : (M (.bar c b)).2 = .bar s) (sum : (us.map (weightAt ℓ d)).sum = 32)
    (pos : ∀ u ∈ us, 0 < weightAt ℓ d u)
    (raw : ∀ u ∈ us, 0 < k u ∧ k u % 32 = 0)
    (sameKey : ∀ u ∈ us, ∀ v ∈ us, k u = k v) :
    Returned d M c b us k false := by
  obtain ⟨xs,scan,_,away,last,on,off⟩ := arrivals k nd eq d
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil us (by intro h; simp [h] at sum)
  obtain ⟨t,ht,aligned,openPhase⟩ := credit c b
  obtain rfl : t = s := Val.bar.inj (ht.symm.trans eq)
  let ls := us.map fun v => (k v,weightAt ℓ d v)
  have keys : ∀ a ∈ ls, a.1 = k u ∧ 0 < a.2 := by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    exact ⟨sameKey v hv u hu,pos _ hv⟩
  have mass : Batch.credit (k u) ls = 32 := by
    unfold ls
    rw [← sum,Batch.credit,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro v hv
    simp [sameKey v hv u hu]
  refine ⟨xs,scan,after_credit credit away last
    (warp_credit aligned openPhase (raw u hu) keys mass),?_,off⟩
  intro v hv
  obtain ⟨r,h,_⟩ := on v hv
  exact ⟨.bar r,.leftover,h⟩

theorem release (nd : us.Nodup) (credit : Cut.Credit ℓ M) (eq : (M (.bar c b)).2 = .bar s)
    (samePhase : same (32 * ((ℓ.nthreads + 31) / 32)) s.phase s
      (us.map fun u => (k u,weightAt ℓ d u)))
    (fill : (us.map fun u => (k u,weightAt ℓ d u)).foldl
      (join (32 * ((ℓ.nthreads + 31) / 32))) s = ⟨s.phase+1,0,0⟩) :
    Returned d M c b us k true := by
  obtain ⟨xs,scan,_,away,last,on,off⟩ := arrivals k nd eq d
  rw [fill] at last
  obtain ⟨ys,reads,unchanged,cols⟩ := Lane.shared_wait (d := d) (e := .past s.phase) nd
    (fun _ => .strong .acquire .cta) (bar_read last) (by simp [Cond.eval])
  refine ⟨xs ++ ys,?_,?_,?_,?_⟩
  · rw [Timeline.events_append]
    exact scan.append reads
  · rw [Timeline.events_append,List.foldl_append,unchanged]
    exact after_credit credit away last ⟨rfl,.inl rfl⟩
  · intro u hu
    obtain ⟨v,hv,hp⟩ := on u hu
    refine ⟨.bar v,.bar ⟨s.phase+1,0,0⟩,?_⟩
    rw [Timeline.column_append,cols,ite_eq_left hu,hv]
    simp only [rowsAt,barEvs,ite_true,Val.phase,hp _ samePhase]
    rfl
  · intro u hu
    rw [Timeline.column_append,cols,ite_eq_right hu,off _ hu]
    rfl

theorem pending (nd : us.Nodup) (ok : M.Ok) (eq : (M (.bar c b)).2 = .bar s)
    (samePhase : same (32 * ((ℓ.nthreads + 31) / 32)) s.phase s
      (us.map fun u => (k u,weightAt ℓ d u)))
    (short : ((us.map fun u => (k u,weightAt ℓ d u)).foldl
      (join (32 * ((ℓ.nthreads + 31) / 32))) s).phase = s.phase) :
    ∃ xs : Timeline (Th ℓ),
      let N := (Timeline.events xs).foldl Effect.advance M
      Scan d M (Timeline.events xs) ∧ N.Ok ∧ (∀ l, l ≠ .bar c b → N l = M l) ∧
      (∀ u ∈ us, ∃ v w, Timeline.column xs u = (Lane.rows (rowsAt d c b k true u v w)).take 1 ∧
        ∀ L : Mem, L (.bar c b) = N (.bar c b) → Stalled d L ⟨rowsAt d c b k true u v w,[]⟩ 1) ∧
      (∀ u ∉ us, Timeline.column xs u = []) := by
  obtain ⟨xs,scan,ok',away,last,on,off⟩ := arrivals k nd eq d
  let z := (us.map fun u => (k u,weightAt ℓ d u)).foldl
    (join (32 * ((ℓ.nthreads + 31) / 32))) s
  refine ⟨xs,scan,ok' ok,away,?_,off⟩
  intro u hu
  obtain ⟨v,hv,hp⟩ := on u hu
  refine ⟨.bar v,.bar z,hv,?_⟩
  intro L hl
  have he : v.phase = z.phase := (hp _ samePhase).trans short.symm
  refine ⟨⟨[.bar c b],.read (.strong .acquire .cta) (.wait (.past v.phase)) (.bar z)⟩,
    .bar z,rfl,rfl,by simp,bar_read (by rw [hl]; exact last),?_⟩
  simp [Op.withVal,Op.answers,Cond.eval,he]

end Lachesis.Realizable.Batch
