import Proofs.Small.RingKernel.Kernel

/-!
# The ring kernel's events

What `RingKernel`'s annotation says of a thread's records, read as events: an annotated thread's records are a prefix of
its records to its exit (`recs`), or end at a failed meeting (`prefix_of`); round `m` of a loop is its records
`18·m` on from the loop's first (`Proofs/Kit/Events.lean`'s `mem_posFrom_flatMap`), so each event of a thread is, by its position,
one of the kernel's: a parameter load, an `mbarrier.init`, the barrier's, a round's wait, store or load and arrive, the
reader's output store, the exit (`Shape`, `shape`).
-/

namespace Lachesis.RingKernel

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- **A thread's records to its exit**: the records up to the loops, then the producer's (`t = 0`) rounds `xs` and its
exit, or a reader's rounds `ys`, its store of its sum to `ls` and its exit. -/
def recs (t : Nat) (v0 v1 : Val) (c : MbCount) (env : Env Reg Loc) (i : Offers) (u0 w0 u w : Val)
    (xs : List (Val × Val × Val)) (ys : List (Val × Val × Val × Nat × Val)) (ls : List Loc) : List (StepOut Loc) :=
  base t v0 v1 c env i u0 w0 u w ++
    if t = 0 then rounds pR xs ++ [e, e, ex] else rounds cR ys ++ [e, e, e, e, e, stS ls (sum ys % 2 ^ 32), ex]

section Ann

variable {t B : Nat} {v0 v1 : Val} {q N : Nat} {c : MbCount} {env : Env Reg Loc} {i : Offers} {u0 w0 u w : Val}
  {xs : List (Val × Val × Val)} {ys : List (Val × Val × Val × Nat × Val)} {s : TState Reg} {rs : List (StepOut Loc)}

/-- The producer's loop lines. -/
theorem ann_prod {k : Nat} (h1 : 15 ≤ k) (h2 : k ≤ 32) : ann t B v0 v1 q N c env i u0 w0 u w xs ys k s rs ↔
    prodL N (base t v0 v1 c env i u0 w0 u w) xs (k - 15) s rs ∧ t = 0 := by
  interval_cases k <;> exact Iff.rfl

/-- A reader's loop lines. -/
theorem ann_cons {k : Nat} (h1 : 33 ≤ k) (h2 : k ≤ 50) : ann t B v0 v1 q N c env i u0 w0 u w xs ys k s rs ↔
    consL t q N (base t v0 v1 c env i u0 w0 u w) ys (k - 33) s rs := by
  interval_cases k <;> exact Iff.rfl

end Ann

/-- **An annotated thread's records** are a prefix of its records to its exit, or end at a failed meeting, at line 13;
a reader's store is to the bytes of the pointer its first load returned (`q`) plus `4·%tid.x`; its rounds are no more
than the number its second parameter load read, all of them and its records whole once exited (line 59). -/
theorem prefix_le {t B : Nat} {env : Env Reg Loc} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A t B env s rs) :
    ∃ v0 v1 q N c, Loaded 8 v0 q ∧ Loaded 4 v1 N ∧ mbCount (B - 1) = some c ∧
      ((s.pc = 11 ∧ ∃ i, rs = pre t v0 v1 c ++ [bad env i]) ∨
      ∃ i u0 w0 u w xs ys ls, (ls = [] ∨ env.bytes (.sp .global) 4 4 ((q + 4 * t) % 2 ^ 64) = some ls) ∧
        (if t = 0 then xs.length else ys.length) ≤ N % 2 ^ 32 ∧
        rs <+: recs t v0 v1 c env i u0 w0 u w xs ys ls ∧
        (s.pc = 57 → (if t = 0 then xs.length else ys.length) = N % 2 ^ 32 ∧
          rs = recs t v0 v1 c env i u0 w0 u w xs ys ls)) := by
  obtain ⟨hle, v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hq, hN, hc, hA⟩ := hA
  refine ⟨v0, v1, q, N, c, hq, hN, hc, ?_⟩
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  rw [hpc]
  rcases (show k ≤ 14 ∨ (15 ≤ k ∧ k ≤ 32) ∨ (33 ≤ k ∧ k ≤ 50) ∨ 51 ≤ k by omega) with hk | hk | hk | hk
  · interval_cases k <;> simp only [ann] at hA
    all_goals try casesm* _ ∧ _
    all_goals try subst_vars
    -- the barrier's line: before the meeting, or after a failed one
    all_goals try (rcases ‹_ ∨ _› with ⟨-, rfl⟩ | ⟨-, i', -, rfl⟩
                   · exact .inr ⟨i, u0, w0, u, w, [], [], [], .inl rfl, by simp, by
                       simp only [recs, base, List.append_assoc]; exact List.prefix_append _ _, by omega⟩
                   · exact .inl ⟨rfl, i', rfl⟩)
    all_goals refine .inr ⟨i, u0, w0, u, w, [], [], [], .inl rfl, by simp, ?_, by omega⟩
    all_goals first
      | (simp only [recs, base, List.append_assoc]; exact (List.prefix_append_right_inj _).2 (by simp))
      | (rw [List.prefix_iff_eq_take]; simp [recs, base, pre])
  · rw [ann_prod hk.1 hk.2] at hA
    obtain ⟨⟨-, -, hlen, -, x, rfl⟩, rfl⟩ := hA
    by_cases hlt : xs.length < N % 2 ^ 32
    · refine .inr ⟨i, u0, w0, u, w, xs ++ [x], [], [], .inl rfl,
        (by simp only [↓reduceIte, List.length_append, List.length_singleton]; omega), ?_, by omega⟩
      simp only [recs, ↓reduceIte, rounds_snoc, List.append_assoc]
      exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2
        ((List.take_prefix _ _).trans (List.prefix_append _ _)))
    · -- all its rounds made, before its loop's test: its records so far begin its exit's
      have hj : k - 15 < 2 := by by_contra hj; rw [ite_eq_right hj] at hlen; exact hlt hlen
      rw [ite_eq_left hj] at hlen
      refine .inr ⟨i, u0, w0, u, w, xs, [], [], .inl rfl, (by simp only [↓reduceIte]; omega), ?_, by omega⟩
      simp only [recs, ↓reduceIte, List.append_assoc]
      refine (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 ?_)
      rcases (show k - 15 = 0 ∨ k - 15 = 1 by omega) with h | h <;> rw [h] <;> simp [pR]
  · rw [ann_cons hk.1 hk.2] at hA
    obtain ⟨-, ht, -, -, -, -, hlen, y, -, -, rfl⟩ := hA
    by_cases hlt : ys.length < N % 2 ^ 32
    · refine .inr ⟨i, u0, w0, u, w, [], ys ++ [y], [], .inl rfl,
        (by simp only [ht, ↓reduceIte, List.length_append, List.length_singleton]; omega), ?_, by omega⟩
      simp only [recs, ht, ↓reduceIte, rounds_snoc, List.append_assoc]
      exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2
        ((List.take_prefix _ _).trans (List.prefix_append _ _)))
    · have hj : k - 33 < 2 := by by_contra hj; rw [ite_eq_right hj] at hlen; exact hlt hlen
      rw [ite_eq_left hj] at hlen
      refine .inr ⟨i, u0, w0, u, w, [], ys, [], .inl rfl, (by simp only [ht, ↓reduceIte]; omega), ?_, by omega⟩
      simp only [recs, ht, ↓reduceIte, List.append_assoc]
      refine (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 ?_)
      rcases (show k - 33 = 0 ∨ k - 33 = 1 by omega) with h | h <;> rw [h] <;> simp [cR]
  · by_cases ht : t = 0
    · subst ht
      interval_cases k <;> simp only [ann] at hA
      all_goals try casesm* _ ∧ _, _ ∨ _, ∃ _, _
      all_goals try subst_vars
      all_goals try (exfalso; simp_all; done)
      all_goals exact .inr ⟨i, u0, w0, u, w, xs, ys, [], .inl rfl, by simp_all, by
        simp only [recs, ↓reduceIte, List.append_assoc]
        exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (by simp)),
        by simp_all [recs]⟩
    · interval_cases k <;> simp only [ann] at hA
      all_goals try casesm* _ ∧ _, _ ∨ _, ∃ _, _
      all_goals try subst_vars
      all_goals try (exfalso; simp_all; done)
      all_goals first
        | exact .inr ⟨i, u0, w0, u, w, xs, ys, ‹List Loc›, .inr ‹_›, by simp_all, by
            simp only [recs, ht, ↓reduceIte, List.append_assoc]
            exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (by simp)),
            by simp_all [recs]⟩
        | exact .inr ⟨i, u0, w0, u, w, xs, ys, [], .inl rfl, by simp_all, by
            simp only [recs, ht, ↓reduceIte, List.append_assoc]
            exact (List.prefix_append_right_inj _).2 ((List.prefix_append_right_inj _).2 (by simp)),
            by simp_all [recs]⟩

/-- `prefix_le` without the rounds: a prefix of the records to the exit, or ending at a failed meeting. -/
theorem prefix_of {t B : Nat} {env : Env Reg Loc} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A t B env s rs) :
    ∃ v0 v1 q c, Loaded 8 v0 q ∧ mbCount (B - 1) = some c ∧ ((∃ i, rs = pre t v0 v1 c ++ [bad env i]) ∨
      ∃ i u0 w0 u w xs ys ls, (ls = [] ∨ env.bytes (.sp .global) 4 4 ((q + 4 * t) % 2 ^ 64) = some ls) ∧
        rs <+: recs t v0 v1 c env i u0 w0 u w xs ys ls) :=
  let ⟨v0, v1, q, _, c, hq, _, hc, h⟩ := prefix_le hA
  ⟨v0, v1, q, c, hq, hc, h.imp (fun h => h.2) fun ⟨i, u0, w0, u, w, xs, ys, ls, hls, _, hp, _⟩ =>
    ⟨i, u0, w0, u, w, xs, ys, ls, hls, hp⟩⟩

/-- **A loop's events**: the events of the records of rounds `xs` numbered from `n`, each round giving `K` records,
are round `m`'s numbered from `n + K·m`. -/
theorem mem_posFrom_rounds {α : Type} {f : Nat → α → List (StepOut Loc)} {K : Nat} (hK : ∀ m a, (f m a).length = K)
    (xs : List α) (n : Nat) (x : Nat × Nat × Nat × Ev Loc) :
    x ∈ posFrom n (rounds f xs) ↔ ∃ m a, xs[m]? = some a ∧ x ∈ posFrom (n + K * m) (f m a) := by
  rw [rounds, mem_posFrom_flatMap (f := fun p : α × Nat => f p.2 p.1) (k := K) (fun p => hK p.2 p.1)]
  constructor
  · rintro ⟨m, p, hp, hx⟩
    rw [List.getElem?_zipIdx] at hp
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hp
    exact ⟨m, a, ha, by simpa using hx⟩
  · rintro ⟨m, a, ha, hx⟩
    exact ⟨m, (a, m), by rw [List.getElem?_zipIdx, ha]; simp, hx⟩

/-- The barrier's record: after the records before it, 13 of thread 0's, 9 of a reader's. -/
def pl (t : Nat) : Nat := if t = 0 then 11 else 7

/-- **What a thread's event is**, by its position: a parameter load; thread 0's `mbarrier.init`s; the barrier's meeting,
its warp arrival and wait, its round arrival and wait; the producer's round `m`: its test and wait on `empty[m % 2]`,
its store of `m` to `slot[m % 2]`, its arrive on `full[m % 2]`; a reader's round `m`: its test and wait on
`full[m % 2]`, its load of `slot[m % 2]`, its arrive on `empty[m % 2]`; a reader's store of its sum through its
pointer; the exit. -/
def Shape (env : Env Reg Loc) (B t i k j : Nat) (x : Ev Loc) : Prop :=
  (i = 0 ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨p0, .read .weak .ret v⟩) ∨
  (i = 1 ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨p1, .read .weak .ret v⟩) ∨
  (t = 0 ∧ k = 0 ∧ j = 0 ∧ ∃ w < 2, (i = 7 + w ∧ x = .acc ⟨(mb "full" w), .fresh c1⟩) ∨
    (i = 9 + w ∧ ∃ c, mbCount (B - 1) = some c ∧ x = .acc ⟨(mb "empty" w), .fresh c⟩)) ∨
  (i = pl t ∧ k = 0 ∧ j = 0 ∧ ∃ ins, x = .meet (wl env) { site := 11, arg := 0 } ins) ∨
  (i = pl t ∧ k = 0 ∧ j = 1 ∧ ∃ u0, x = .acc ⟨[wl env], .rmw .weak .rendezvousArrive none u0⟩) ∨
  (i = pl t ∧ k = 1 ∧ j = 0 ∧ ∃ w0, x = .acc ⟨[wl env], .read .weak (.wait (.reached (env.peers))) w0⟩) ∨
  (i = pl t ∧ k = 2 ∧ j = 0 ∧ ∃ u,
    x = .acc ⟨[rl env], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∨
  (i = pl t ∧ k = 3 ∧ j = 0 ∧ ∃ q w, x = .acc ⟨[rl env], .read (.strong .acquire .cta) (.wait (.past q)) w⟩) ∨
  (t = 0 ∧ j = 0 ∧ ∃ m,
    (i = 24 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "empty" (m % 2)), .read (.strong .relaxed .cta) (.test (.parity (m / 2 % 2 == 0))) v⟩) ∨
    (i = 24 + 18 * m ∧ k = 1 ∧ ∃ v,
      x = .acc ⟨(mb "empty" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 0))) v⟩) ∨
    (i = 27 + 18 * m ∧ k = 0 ∧ x = .acc ⟨(sl (m % 2)), .write .weak (m % 2 ^ 32)⟩) ∨
    (i = 30 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "full" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) ∨
  (t ≠ 0 ∧ j = 0 ∧ ∃ m,
    (i = 19 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "full" (m % 2)), .read (.strong .relaxed .cta) (.test (.parity (m / 2 % 2 == 1))) v⟩) ∨
    (i = 19 + 18 * m ∧ k = 1 ∧ ∃ v,
      x = .acc ⟨(mb "full" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 1))) v⟩) ∨
    (i = 22 + 18 * m ∧ k = 0 ∧ ∃ v, x = .acc ⟨(sl (m % 2)), .read .weak .ret v⟩) ∨
    (i = 26 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "empty" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) ∨
  (t ≠ 0 ∧ pl t < i ∧ k = 0 ∧ j = 0 ∧ ∃ ls n, x = .acc ⟨ls, .write .weak n⟩ ∧
    (ls = [] ∨ ∃ a, env.bytes (.sp .global) 4 4 a = some ls)) ∨
  x = .exit

theorem pR_length (m : Nat) (a : Val × Val × Val) : (pR m a).length = 18 := rfl
theorem cR_length (m : Nat) (a : Val × Val × Val × Nat × Val) : (cR m a).length = 18 := rfl

section ShapeIntro

variable {env : Env Reg Loc} {B i k : Nat} {x : Ev Loc}

theorem shape_init (h : ∃ w < 2, (i = 7 + w ∧ x = .acc ⟨(mb "full" w), .fresh c1⟩) ∨
    (i = 9 + w ∧ ∃ c, mbCount (B - 1) = some c ∧ x = .acc ⟨(mb "empty" w), .fresh c⟩)) : Shape env B 0 i 0 0 x :=
  .inr (.inr (.inl ⟨rfl, rfl, rfl, h⟩))

theorem shape_prod (m : Nat) (h : (i = 24 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "empty" (m % 2)), .read (.strong .relaxed .cta) (.test (.parity (m / 2 % 2 == 0))) v⟩) ∨
    (i = 24 + 18 * m ∧ k = 1 ∧ ∃ v,
      x = .acc ⟨(mb "empty" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 0))) v⟩) ∨
    (i = 27 + 18 * m ∧ k = 0 ∧ x = .acc ⟨(sl (m % 2)), .write .weak (m % 2 ^ 32)⟩) ∨
    (i = 30 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "full" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) :
    Shape env B 0 i k 0 x := by
  rw [Shape]; iterate 8 right
  left; exact ⟨rfl, rfl, m, h⟩

theorem shape_cons {t : Nat} (ht : t ≠ 0) (m : Nat) (h : (i = 19 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "full" (m % 2)), .read (.strong .relaxed .cta) (.test (.parity (m / 2 % 2 == 1))) v⟩) ∨
    (i = 19 + 18 * m ∧ k = 1 ∧ ∃ v,
      x = .acc ⟨(mb "full" (m % 2)), .read (.strong .acquire .cta) (.wait (.parity (m / 2 % 2 == 1))) v⟩) ∨
    (i = 22 + 18 * m ∧ k = 0 ∧ ∃ v, x = .acc ⟨(sl (m % 2)), .read .weak .ret v⟩) ∨
    (i = 26 + 18 * m ∧ k = 0 ∧ ∃ v,
      x = .acc ⟨(mb "empty" (m % 2)), .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) :
    Shape env B t i k 0 x := by
  rw [Shape]; iterate 9 right
  left; exact ⟨ht, rfl, m, h⟩

end ShapeIntro

/-- **Every event of an annotated thread has its position's shape.** -/
theorem shape {t B : Nat} {env : Env Reg Loc} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A t B env s rs)
    {i k j : Nat} {x : Ev Loc} (hp : (i, k, j, x) ∈ positions rs) : Shape env B t i k j x := by
  rcases prefix_of hA with ⟨v0, v1, q, c, -, hc, ⟨i', rfl⟩ | ⟨i', u0, w0, u, w, xs, ys, ls, hls, hpre⟩⟩
  · by_cases ht : t = 0
    · subst ht
      simp [positions, posFrom, pre, bad, ldP, ini, e] at hp
      rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      all_goals first | (simp [Shape, pl]; done) | exact shape_init ⟨0, by decide, .inl ⟨rfl, rfl⟩⟩ |
        exact shape_init ⟨1, by decide, .inl ⟨rfl, rfl⟩⟩ | exact shape_init ⟨0, by decide, .inr ⟨rfl, _, hc, rfl⟩⟩ |
        exact shape_init ⟨1, by decide, .inr ⟨rfl, _, hc, rfl⟩⟩
    · simp [positions, posFrom, pre, bad, ldP, ini, e, ht] at hp
      rcases hp with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      all_goals simp [Shape, pl, ht]
  · have hp' := (positions_prefix hpre hp).1
    simp only [positions, recs, posFrom_append, List.mem_append] at hp'
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte, posFrom_append, List.mem_append, mem_posFrom_rounds pR_length] at hp'
      rcases hp' with hb | ⟨m, a, -, hr⟩ | hr
      · simp [posFrom, base, pre, bar, ldP, ini, e] at hb
        rcases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        all_goals first | (simp [Shape, pl]; done) | exact shape_init ⟨0, by decide, .inl ⟨rfl, rfl⟩⟩ |
          exact shape_init ⟨1, by decide, .inl ⟨rfl, rfl⟩⟩ | exact shape_init ⟨0, by decide, .inr ⟨rfl, _, hc, rfl⟩⟩ |
          exact shape_init ⟨1, by decide, .inr ⟨rfl, _, hc, rfl⟩⟩
      · simp [posFrom, pR, wt, stS, arr, e, base, pre] at hr
        rcases hr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        all_goals first | exact shape_prod m (.inl ⟨by omega, rfl, _, rfl⟩) |
          exact shape_prod m (.inr (.inl ⟨by omega, rfl, _, rfl⟩)) |
          exact shape_prod m (.inr (.inr (.inl ⟨by omega, rfl, rfl⟩))) |
          exact shape_prod m (.inr (.inr (.inr ⟨by omega, rfl, _, rfl⟩)))
      · simp [posFrom, ex, e] at hr
        obtain ⟨-, -, -, rfl⟩ := hr
        simp [Shape]
    · simp only [ht, ↓reduceIte, posFrom_append, List.mem_append, mem_posFrom_rounds cR_length] at hp'
      rcases hp' with hb | ⟨m, a, -, hr⟩ | hr
      · simp [posFrom, base, pre, bar, ldP, ini, e, ht] at hb
        rcases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        all_goals simp [Shape, pl, ht]
      · simp [posFrom, cR, wt, ldP, arr, e, base, pre, ht] at hr
        rcases hr with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
        all_goals first | exact shape_cons ht m (.inl ⟨by omega, rfl, _, rfl⟩) |
          exact shape_cons ht m (.inr (.inl ⟨by omega, rfl, _, rfl⟩)) |
          exact shape_cons ht m (.inr (.inr (.inl ⟨by omega, rfl, _, rfl⟩))) |
          exact shape_cons ht m (.inr (.inr (.inr ⟨by omega, rfl, _, rfl⟩)))
      · simp [posFrom, ex, e, stS] at hr
        rcases hr with ⟨hi, rfl, rfl, rfl⟩ | ⟨-, -, -, rfl⟩
        · rw [Shape]; iterate 10 right
          left; exact ⟨ht, by simp [base, pre, pl, ht] at hi ⊢; omega, rfl, rfl, ls, _, rfl, hls.imp_right fun h => ⟨_, h⟩⟩
        · simp [Shape]

/-! ## Where a record is -/

/-- An event's record is one of the records. -/
theorem pos_lt {rs : List (StepOut Loc)} {i k j : Nat} {x : Ev Loc} (hp : (i, k, j, x) ∈ positions rs) : i < rs.length :=
  (positions_prefix (List.prefix_refl rs) hp).2

theorem rounds_length {α : Type} {f : Nat → α → List (StepOut Loc)} {K : Nat} (hK : ∀ m a, (f m a).length = K)
    (xs : List α) : (rounds f xs).length = K * xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [rounds]
  | append_singleton xs x ih => rw [rounds_snoc, List.length_append, ih, hK]; simp [Nat.mul_succ]

/-- **Round `m`'s records** are the rounds' records `K·m` on. -/
theorem rounds_get {α : Type} {f : Nat → α → List (StepOut Loc)} {K : Nat} (hK : ∀ m a, (f m a).length = K)
    {xs : List α} {m : Nat} {a : α} (ha : xs[m]? = some a) {r : Nat} (hr : r < K) :
    (rounds f xs)[K * m + r]? = (f m a)[r]? := by
  induction xs using List.reverseRecOn with
  | nil => simp at ha
  | append_singleton xs x ih =>
    rw [rounds_snoc]
    rcases Nat.lt_or_ge m xs.length with h | h
    · have h1 : K * m + r < (rounds f xs).length := by
        rw [rounds_length hK]
        calc K * m + r < K * (m + 1) := by rw [Nat.mul_succ]; omega
          _ ≤ K * xs.length := Nat.mul_le_mul_left _ h
      rw [List.getElem?_append_left h1, ih (by rwa [List.getElem?_append_left h] at ha)]
    · have hm : m = xs.length := by have := (List.getElem?_eq_some_iff.1 ha).1; simp at this; omega
      subst hm
      rw [List.getElem?_append_right (by rw [rounds_length hK]; omega), rounds_length hK]
      simp at ha; subst ha; simp

section Recs

variable {t B : Nat} {env : Env Reg Loc} {s : TState Reg} {rs : List (StepOut Loc)}

/-- A record of a prefix is the whole's. -/
theorem prefix_get {rs rs' : List (StepOut Loc)} (h : rs <+: rs') {i : Nat} (hi : i < rs.length) : rs[i]? = rs'[i]? := by
  obtain ⟨u, rfl⟩ := h; exact (List.getElem?_append_left hi).symm

theorem base_length {t : Nat} {v0 v1 : Val} {c : MbCount} {env : Env Reg Loc} {i : Offers} {u0 w0 u w : Val} :
    (base t v0 v1 c env i u0 w0 u w).length = pl t + 4 := by
  unfold base pre pl; split <;> simp

/-- **The producer's wait of round `m`**, where its records reach it. -/
theorem prod_rec (hA : A 0 B env s rs) {m : Nat} (hm : 24 + 18 * m < rs.length) :
    ∃ v w, rs[24 + 18 * m]? = some (wt (mb "empty" (m % 2)) (m / 2 % 2 == 0) v w) := by
  obtain ⟨v0, v1, q, c, -, -, ⟨i, rfl⟩ | ⟨i, u0, w0, u, w, xs, ys, ls, -, hpre⟩⟩ := prefix_of hA
  · exfalso; simp [pre] at hm; omega
  · have hlen := hpre.length_le
    simp only [recs, ↓reduceIte, List.length_append, base_length, rounds_length pR_length] at hlen
    simp [pl] at hlen
    obtain ⟨a, ha⟩ : ∃ a, xs[m]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨a.1, a.2.1, ?_⟩
    rw [prefix_get hpre hm]
    have hidx : 24 + 18 * m = (base 0 v0 v1 c env i u0 w0 u w).length + (18 * m + 9) := by
      rw [base_length]; simp [pl]; omega
    simp only [recs, ↓reduceIte, hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [rounds_length pR_length]; omega), rounds_get pR_length ha (by norm_num)]
    rfl

/-- **A reader's wait of round `m`**, where its records reach it. -/
theorem cons_rec (hA : A t B env s rs) (ht : t ≠ 0) {m : Nat} (hm : 19 + 18 * m < rs.length) :
    ∃ v w, rs[19 + 18 * m]? = some (wt (mb "full" (m % 2)) (m / 2 % 2 == 1) v w) := by
  obtain ⟨v0, v1, q, c, -, -, ⟨i, rfl⟩ | ⟨i, u0, w0, u, w, xs, ys, ls, -, hpre⟩⟩ := prefix_of hA
  · exfalso; simp [pre, ht] at hm; omega
  · have hlen := hpre.length_le
    simp only [recs, ht, ↓reduceIte, List.length_append, base_length, rounds_length cR_length] at hlen
    simp [pl, ht] at hlen
    obtain ⟨a, ha⟩ : ∃ a, ys[m]? = some a := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    refine ⟨a.1, a.2.1, ?_⟩
    rw [prefix_get hpre hm]
    have hidx : 19 + 18 * m = (base t v0 v1 c env i u0 w0 u w).length + (18 * m + 8) := by
      rw [base_length]; simp [pl, ht]; omega
    simp only [recs, ht, ↓reduceIte, hidx, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by rw [rounds_length cR_length]; omega), rounds_get cR_length ha (by norm_num)]
    rfl

/-- **The barrier's record**, where a thread's records pass it. -/
theorem bar_rec (hA : A t B env s rs) (hm : pl t + 1 < rs.length) :
    ∃ i u0 w0 u w, rs[pl t]? = some (bar env i u0 w0 u w) := by
  obtain ⟨v0, v1, q, c, -, -, ⟨i, rfl⟩ | ⟨i, u0, w0, u, w, xs, ys, ls, -, hpre⟩⟩ := prefix_of hA
  · exfalso; by_cases ht : t = 0 <;> simp [pre, pl, ht] at hm <;> omega
  · refine ⟨i, u0, w0, u, w, ?_⟩
    rw [prefix_get hpre (by omega)]
    by_cases ht : t = 0
    · subst ht; simp [recs, base, pre, pl]
    · simp [recs, base, pre, pl, ht]

/-- **Thread 0's `mbarrier.init`s**, where its records reach them. -/
theorem init_rec (hA : A 0 B env s rs) {w : Nat} (hw : w < 2) (hm : 11 < rs.length) :
    rs[7 + w]? = some (ini (mb "full" w) c1) ∧
      ∃ c, mbCount (B - 1) = some c ∧ rs[9 + w]? = some (ini (mb "empty" w) c) := by
  obtain ⟨v0, v1, q, c, -, hc, ⟨i, rfl⟩ | ⟨i, u0, w0, u, w', xs, ys, ls, -, hpre⟩⟩ := prefix_of hA
  · refine ⟨?_, c, hc, ?_⟩ <;> interval_cases w <;> simp [pre]
  · refine ⟨?_, c, hc, ?_⟩
    · rw [prefix_get hpre (i := 7 + w) (by omega)]; interval_cases w <;> simp [recs, base, pre]
    · rw [prefix_get hpre (i := 9 + w) (by omega)]; interval_cases w <;> simp [recs, base, pre]

/-- **A write of a byte of no shared variable** is a reader's store, to the bytes of the pointer its first load
returned plus `4·%tid.x`. -/
theorem store_rec (hA : A t B env s rs) {i k j : Nat} {ls : List Loc} {nn : Nat}
    (hp : (i, k, j, Ev.acc ⟨ls, .write .weak nn⟩) ∈ positions rs) {l : Loc} (hl : l ∈ ls)
    (hpl : l.ByteAt none) :
    ∃ v0 q, Loaded 8 v0 q ∧ rs[0]? = some (ldP p0 v0) ∧
      env.bytes (.sp .global) 4 4 ((q + 4 * t) % 2 ^ 64) = some ls := by
  have hlt := pos_lt hp
  rcases prefix_of hA with ⟨v0, v1, q, c, hq, hc, ⟨i', rfl⟩ | ⟨i', u0, w0, u, w, xs, ys, ls', hls, hpre⟩⟩
  · exfalso
    by_cases ht : t = 0 <;> simp [positions, posFrom, pre, bad, ldP, ini, e, ht] at hp
  · have hp' := (positions_prefix hpre hp).1
    simp only [positions, recs, posFrom_append, List.mem_append] at hp'
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte, posFrom_append, List.mem_append, mem_posFrom_rounds pR_length] at hp'
      exfalso
      rcases hp' with hb | ⟨m, a, -, hr⟩ | hr
      · simp [posFrom, base, pre, bar, ldP, ini, e] at hb
      · simp [posFrom, pR, wt, stS, arr, e] at hr
        obtain ⟨-, -, -, rfl, -⟩ := hr
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl
        simp at hpl
      · simp [posFrom, ex, e] at hr
    · simp only [ht, ↓reduceIte, posFrom_append, List.mem_append, mem_posFrom_rounds cR_length] at hp'
      rcases hp' with hb | ⟨m, a, -, hr⟩ | hr
      · exfalso; simp [posFrom, base, pre, bar, ldP, ini, e, ht] at hb
      · exfalso; simp [posFrom, cR, wt, ldP, arr, e] at hr
      · simp [posFrom, ex, e, stS] at hr
        obtain ⟨hi, -, -, rfl, -⟩ := hr
        refine ⟨v0, q, hq, ?_, hls.resolve_left (by rintro rfl; simp at hl)⟩
        rw [prefix_get hpre (by simp [base_length, pl, ht] at hi; omega)]
        simp [recs, base, pre, ht]

end Recs

end Lachesis.RingKernel
