import Proofs.Router.Contract
import Proofs.Router.Meetings

/-!
# Memory records of a lane, including unfinished runs

A lane writes up to three histogram words, its two scores, possibly
its warp's group score, then (in warp zero) eight private indices,
up to four packed halfwords, two weights and a replay index. Number
these possible writes 0 through 20 in that order. The numbers serve
only to prove that a lane writes each assigned byte at most once.
A missing optional store, or the end of a prefix, needs no event.

Reads of the CTA scores have an earlier CTA wait. Every arrival on the
CTA word has the corresponding publication obligations below. Reads
of private indices have an earlier same-thread store.
-/

namespace Lachesis.Router

open Front

variable {ℓ : KLaunch} (t : Fin ℓ.nctas × Fin ℓ.nthreads) (u : Nat → Offers)

/-- The four bytes of one word in one of the three successive shared
arrays. The common index ranges over 256 + 256 + 8 words. -/
def sharedWord (c k : Nat) : List Loc :=
  let (v, j) := if k < 256 then (sigmoid,k) else
    if k < 512 then (biased,k - 256) else (groups,k - 512)
  (List.range 4).map fun b => .byte v.name (some (c,none)) (4*j+b)

def localWord (k : Nat) : List Loc :=
  (List.range 4).map fun b => .byte depot.name (some (t.1,some t.2)) (4*k+b)

/-- Element and subelement addresses in the actual launch allocations. -/
structure InBuffer (ℓ : KLaunch) (x : Tensor) (off size : Nat) (fp : List Loc) : Prop where
  present : ptr ℓ x ≠ 0
  bound : off + size ≤ bytes ℓ x
  length : fp.length = size
  atByte : ∀ l ∈ fp, ∃ j < size, ℓ.allocLoc 1 (ptr ℓ x + off + j) = some l

inductive Column : Nat → Nat → Prop where
  | routed (h : t.2.val < 8) : Column 0 t.2
  | appended (h : t.2.val < fused ℓ) : Column 1 (8 + t.2.val)

/-- Output array, byte offset, byte count and write number. -/
inductive Output : Tensor → Nat → Nat → Nat → Prop where
  | count (j : Nat) (h : j < 3) :
      Output .counts (4 * (256 * t.1.val + t.2.val + j * (256 * ℓ.grid.1))) 4 j
  | packed {s n} (col : Column t s n) (h : Nat) (hh : h < 2) :
      Output .packed (4 * (t.1.val * (8 + fused ℓ) + n) + 2*h) 2 (14 + 2*s + h)
  | weight {s n} (col : Column t s n) :
      Output .weights (2 * (t.1.val * (8 + fused ℓ) + n)) 2 (18 + s)
  | replay (h : t.2.val < 8) : Output .replay (2 * (8 * t.1.val + t.2.val)) 2 20

/-- The three shared stores, including the election in each warp. -/
inductive Publishes : Nat → Nat → Prop where
  | score : Publishes 3 t.2
  | bias : Publishes 4 (256 + t.2.val)
  | group (h : leader u = t.2.val % 32) : Publishes 5 (512 + t.2.val / 32)

inductive Store : Nat → List Loc → Nat → Prop where
  | output {k x off size fp v} (ho : Output t x off size k) (hp : InBuffer ℓ x off size fp) :
      Store k fp v
  | shared {j p v} (h : Publishes t u j p) : Store j (sharedWord t.1 p) v
  | «local» {j v} (hj : j < 8) (hv : v ≤ 287) : Store (6+j) (localWord t j) v

def Needed (k : Nat) : Prop :=
  k = 3 ∨ k = 4 ∨ (k = 5 ∧ leader u = t.2.val % 32) ∨ (6 ≤ k ∧ k < 14)

/-- A scalar write in a preceding record. -/
def Stored (rs : List (StepOut Loc)) (i : Nat) (fp : List Loc) (n : Nat) : Prop :=
  ∃ j < i, rs[j]? = some ⟨[[.acc ⟨fp,.write .weak n⟩]],[]⟩

/-- The writes owed by a lane at its CTA arrival. -/
def Published (rs : List (StepOut Loc)) (i : Nat) : Prop :=
  (∀ k p, Publishes t u k p → ∃ v, Stored rs i (sharedWord t.1 p) v) ∧ leader u < 32

def Passed (rs : List (StepOut Loc)) (i : Nat) : Prop :=
  ∃ j < i, ∃ r, rs[j]? = some r ∧ ∃ v w, r.own[3]? =
    some [.acc ⟨[.bar t.1 0],.read (.strong .acquire .cta) (.wait (.past v)) w⟩]

variable (rs : List (StepOut Loc))

inductive Input (i : Nat) : List Loc → Prop where
  | param {fp} (hne : fp ≠ []) (h : ∀ l ∈ fp, ∃ b < 224, l = .byte parameter.name none b) :
      Input i fp
  | host {x off size fp} (hi : x.input = true) (hs : 0 < size) (h : InBuffer ℓ x off size fp) :
      Input i fp
  | shared {p} (h : p < 520) (hw : Passed t rs i) : Input i (sharedWord t.1 p)
  | «local» {p v} (h : p < 8) (hw : Stored rs i (localWord t p) v) : Input i (localWord t p)

/-- A record other than an ordinary write. -/
inductive Other (i : Nat) : StepOut Loc → Prop where
  | empty : Other i ⟨[],[]⟩
  | exit : Other i ⟨[[.exit]],[]⟩
  | load {xs} (h : ∀ e ∈ xs, ∃ fp v, e = Ev.acc ⟨fp,.read .weak .ret v⟩ ∧ Input t rs i fp) :
      Other i ⟨[xs],[]⟩
  | warp {a b o ins m} :
      Other i ⟨[[.meet (.meet t.1 (t.2.val/32) m) o ins,
                   .acc ⟨[.meet t.1 (t.2.val/32) m],.rmw .weak .rendezvousArrive none a⟩],
                 [.acc ⟨[.meet t.1 (t.2.val/32) m],.read .weak (.wait (.reached 32)) b⟩]],[]⟩
  | bar {a b o ins v w} (hp : Published t u rs i) :
      Other i ⟨[[.meet (.meet t.1 (t.2.val/32) 6) o ins,
                   .acc ⟨[.meet t.1 (t.2.val/32) 6],.rmw .weak .rendezvousArrive none a⟩],
                 [.acc ⟨[.meet t.1 (t.2.val/32) 6],.read .weak (.wait (.reached 32)) b⟩],
                 [.acc ⟨[.bar t.1 0],.rmw (.strong (.relaxed,.release) .cta) (.bar (0, none) 0 256 1) none v⟩],
                 [.acc ⟨[.bar t.1 0],.read (.strong .acquire .cta) (.wait (.past v.phase)) w⟩]],[]⟩

/-- Certificates at the cut before record `i` and write number `k`. -/
inductive Trace : Nat → Nat → Prop where
  | start : Trace 0 0
  | next {i k r} (prev : Trace i k) (hi : rs[i]? = some r) (h : Other t u rs i r) :
      Trace (i+1) k
  | write {i k fp v} (prev : Trace i k)
      (hi : rs[i]? = some ⟨[[.acc ⟨fp,.write .weak v⟩]],[]⟩) (h : Store t u k fp v) :
      Trace (i+1) (k+1)
  | skip {i k n} (prev : Trace i k) (le : k ≤ n) (h : ∀ j, k ≤ j → j < n → ¬Needed t u j) :
      Trace i n

variable {t u rs} {i j k m : Nat} {r : StepOut Loc}

theorem Trace.at_record (h : Trace t u rs i k) (hj : j < i) (he : rs[j]? = some r) :
    Other t u rs j r ∨ ∃ m < k, Trace t u rs j m ∧ ∃ fp v, Store t u m fp v ∧
      r = ⟨[[.acc ⟨fp,.write .weak v⟩]],[]⟩ := by
  induction h with
  | start => omega
  | next prev hi ho ih =>
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hl
    · exact .inl (Option.some.inj (hi.symm.trans he) ▸ ho)
    exact ih hl
  | write prev hi hw ih =>
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|hl
    · exact .inr ⟨_,Nat.lt_succ_self _,prev,_,_,hw,Option.some.inj (he.symm.trans hi)⟩
    exact (ih hl).imp_right fun ⟨m,hm,h⟩ => ⟨m,by omega,h⟩
  | skip prev le _ ih =>
    exact (ih hj).imp_right fun ⟨m,hm,h⟩ => ⟨m,by omega,h⟩

theorem Trace.stored (h : Trace t u rs i k) (hm : m < k) (hn : Needed t u m) :
    ∃ fp v, Store t u m fp v ∧ Stored rs i fp v := by
  induction h with
  | start => omega
  | skip h le hs ih =>
    exact ih (Nat.lt_of_not_le fun he => hs _ he hm hn)
  | @write i k fp v prev hi hw ih =>
    rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl|hl
    · exact ⟨fp,v,hw,i,Nat.lt_succ_self _,hi⟩
    obtain ⟨fp,v,hh,j,hj,he⟩ := ih hl
    exact ⟨fp,v,hh,j,by omega,he⟩
  | next _ _ _ ih =>
    obtain ⟨fp,v,hh,j,hj,he⟩ := ih hm
    exact ⟨fp,v,hh,j,by omega,he⟩

end Lachesis.Router
