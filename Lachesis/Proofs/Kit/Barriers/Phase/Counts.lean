import Proofs.Kit.Barriers.Phase.Realize

/-! # Find packet occurrences by their local count -/

namespace Lachesis.Exec.Protocol

structure Occurrence (W A : Type) where
  sees : Packet W A → Bool

namespace Occurrence

variable {Q W A : Type} {g : Schedule Q W A} (t : Occurrence W A) (s : Script g)

def time (n : Nat) :=
  (((s.trace.map Stamp.toPacket).take n).map (fun p => (t.sees p).toNat)).sum

theorem monotone : Monotone (t.time s) := by
  apply monotone_nat_of_le_succ
  intro i
  let l := s.trace.map Stamp.toPacket
  by_cases h : i < l.length
  · simp [time,List.take_succ_eq_append_getElem (show i < (s.trace.map Stamp.toPacket).length from h)]
  dsimp only [l] at h
  simp only [time, List.take_of_length_le (le_of_not_gt h),
    List.take_of_length_le ((le_of_not_gt h).trans (Nat.le_succ _)),le_refl]

theorem step {x} (mem : x ∈ s.trace) :
    t.time s (x.rank+1) = t.time s x.rank + (t.sees x.toPacket).toNat := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
  have atX : (s.trace.map Stamp.toPacket)[x.rank]? = some x.toPacket := by
    rw [s.checked.index hi,List.getElem?_map,hi]; rfl
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atX
  simp [time,List.take_succ_eq_append_getElem lt,eq]

theorem find {k n : Nat} (lt : k < t.time s n) :
    ∃ x ∈ s.trace, x.rank < n ∧ t.sees x.toPacket ∧ t.time s x.rank = k := by
  induction n with
  | zero => simp [time] at lt
  | succ n ih =>
    by_cases earlier : k < t.time s n
    · obtain ⟨x,hx,small,rest⟩ := ih earlier
      exact ⟨x,hx,Nat.lt_succ_of_lt small,rest⟩
    have bound : n < s.trace.length := by
      by_contra! h
      have eq : t.time s (n+1) = t.time s n := by
        simp [time,List.take_of_length_le (show (s.trace.map Stamp.toPacket).length ≤ n by simpa using h),
          List.take_of_length_le (show (s.trace.map Stamp.toPacket).length ≤ n+1 by simpa using h.trans (Nat.le_succ _))]
      omega
    let x := s.trace[n]
    have mem : x ∈ s.trace := List.getElem_mem ..
    have rank : x.rank = n := s.checked.index (List.getElem?_eq_getElem bound)
    have eq := t.step s mem
    rw [rank] at eq
    refine ⟨x,mem,rank ▸ Nat.lt_succ_self n,?_⟩
    rw [rank]
    cases hit : t.sees x.toPacket <;> simp [hit] at eq ⊢ <;> omega

theorem earlier {x : Stamp W A} {y}
    (lt : t.time s x.rank < t.time s y) : x.rank < y :=
  lt_of_not_ge fun le => not_le_of_gt lt (t.monotone s le)

theorem unique {x y} (mx : x ∈ s.trace) (my : y ∈ s.trace)
    (atX : t.sees x.toPacket) (atY : t.sees y.toPacket)
    (eq : t.time s x.rank = t.time s y.rank) : x = y := by
  have same : x.rank = y.rank := by
    rcases Nat.lt_trichotomy x.rank y.rank with h|h|h
    · have := t.monotone s h
      rw [t.step s mx,atX] at this
      simp [eq] at this
    · exact h
    have := t.monotone s h
    rw [t.step s my,atY] at this
    simp [eq] at this
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp my
  cases (s.checked.index hi).symm.trans (same.trans (s.checked.index hj))
  exact Option.some.inj (hi.symm.trans hj)

end Occurrence

end Lachesis.Exec.Protocol

/-!
## Later contributions on a path need no list of seat numbers

If a second class catches up at every cut, each first occurrence has
a corresponding second occurrence in the script. Its event need not
be present in the actual execution.
-/

namespace Lachesis.Exec.Protocol.Occurrence

variable {Q W A : Type} (t u : Occurrence W A) (g : Schedule Q W A)

def tally (l : List (Packet W A)) : Nat := (l.map (fun p => (t.sees p).toNat)).sum

def covers (q : Q) : Bool :=
  (g.out q).all fun (l,_) => decide (t.tally l ≤ u.tally l)

variable {t u g} {s : Script g} {x : Stamp W A}

theorem enough (ok : ∀ q, t.covers u g q) {q l} (path : g.Path q l) :
    t.tally l ≤ u.tally l := by
  induction path with
  | stop => exact le_rfl
  | @more q xs r ys edge _ ih =>
    have le : t.tally xs ≤ u.tally xs := of_decide_eq_true (List.all_eq_true.mp (ok q) _ edge)
    simpa [tally] using Nat.add_le_add le ih

theorem partner (ok : ∀ q, t.covers u g q) (mem : x ∈ s.trace) (hit : t.sees x.toPacket) :
    ∃ y ∈ s.trace, u.sees y.toPacket ∧ u.time s y.rank = t.time s x.rank := by
  have total (v : Occurrence W A) : v.time s s.trace.length = v.tally (s.trace.map Stamp.toPacket) := by
    unfold time tally
    rw [List.take_of_length_le (by simp)]
  have lt : x.rank < s.trace.length := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    rw [s.checked.index hi]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have le := enough ok s.path
  rw [← total,← total] at le
  have before := t.monotone s lt
  rw [t.step s mem,hit,Bool.toNat_true] at before
  obtain ⟨y,hy,_,ok⟩ := u.find s (before.trans le)
  exact ⟨_,hy,ok⟩

end Lachesis.Exec.Protocol.Occurrence

/-!
## Linear facts across a cut

The weight may count arrivals, bytes, rounds, or a signed difference.
Check a proposed sum at the cuts, and an arbitrary Boolean condition
on its value immediately before a packet. No loop bound enters the proof.
-/

namespace Lachesis.Exec.Protocol

variable {Q W A : Type}

structure Balance (Q W A : Type) where
  weight : Packet W A → Int
  value : Q → Int
  test : Packet W A → Int → Bool

namespace Balance

variable (b : Balance Q W A)

def total (ps : List (Packet W A)) : Int := (ps.map b.weight).sum

theorem append (xs ys) : b.total (xs ++ ys) = b.total xs + b.total ys := by
  simp [total]

def scan : List (Packet W A) → Int → Bool
  | [], _ => true
  | p :: ps, z => b.test p z && scan ps (z + b.weight p)

def check (g : Schedule Q W A) (q : Q) : Bool :=
  (g.out q).all fun (xs,r) =>
    b.value q + b.total xs == b.value r && b.scan xs (b.value q)

variable {b} {g : Schedule Q W A} {xs ys : List (Packet W A)}
  {u v : Int} {q : Q} {p : Packet W A}

theorem join (l : b.scan xs u) (r : b.scan ys (u + b.total xs)) :
    b.scan (xs ++ ys) u := by
  induction xs generalizing u with
  | nil => simpa [total] using r
  | cons x xs ih =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp l
    exact Bool.and_eq_true_iff.mpr ⟨yes,ih more (by simpa [total,add_assoc] using r)⟩

theorem visit (h : b.scan (xs ++ p :: ys) u) : b.test p (u + b.total xs) := by
  induction xs generalizing u with
  | nil => simpa [total] using (Bool.and_eq_true_iff.mp h).1
  | cons x xs ih => simpa [total,add_assoc] using ih (Bool.and_eq_true_iff.mp h).2

theorem follows (ok : ∀ q, b.check g q) (path : g.Path q xs) : b.scan xs (b.value q) := by
  induction path with
  | stop => rfl
  | @more q ps r tail edge _ ih =>
    obtain ⟨sum,good⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (ok q) _ edge)
    exact join good (by rw [beq_iff_eq.mp sum]; exact ih)

theorem at_packet (ok : ∀ q, b.check g q) (start : b.value g.start = 0)
    (path : g.Path g.start (xs ++ p :: ys)) : b.test p (b.total xs) := by
  simpa [start] using visit (follows ok path)

end Balance

end Lachesis.Exec.Protocol

/-!
## Relate a word to any count in a role's stream

The test sees the phase difference in seats, including the position
within this phase. It can distinguish the first post of a transaction
from the final one even though both count in the same phase.
-/

namespace Lachesis.Exec.Protocol

variable {Q W A : Type} [DecidableEq W]

structure Relative (Q W A : Type) where
  word : W
  tick : Packet W A → Nat
  value : Q → Int := fun _ => 0
  test : Packet W A → Int → Bool

namespace Relative

variable (r : Relative Q W A) (g : Schedule Q W A)

def balance : Balance Q W A where
  weight p := Int.ofNat (Packet.paid r.word p) - Int.ofNat (r.tick p * (g.mode r.word).slots)
  value := r.value
  test p z := p.word != r.word || r.test p z

def count (xs : List (Packet W A)) := (xs.map r.tick).sum

theorem total (xs) : (r.balance g).total xs =
    Int.ofNat (xs.map (Packet.paid r.word)).sum -
      Int.ofNat (r.count xs * (g.mode r.word).slots) := by
  induction xs with
  | nil => simp [Balance.total,count]
  | cons x xs ih =>
    simp only [Balance.total,balance,count,List.map_cons,List.sum_cons,add_mul,
      Int.ofNat_eq_natCast,Nat.cast_add] at ih ⊢
    rw [ih]
    omega

variable {g r} {z : Script g} {x : Stamp W A}

theorem mark (valid : ∀ q, (r.balance g).check g q) (init : r.value g.start = 0)
    (member : x ∈ z.trace) (word : x.word = r.word) :
    r.test x.toPacket (Int.ofNat (x.phase * (g.mode r.word).slots + x.start) -
      Int.ofNat (r.count ((z.trace.map Stamp.toPacket).take x.rank) * (g.mode r.word).slots)) := by
  have num := (z.checked.numbered x member).2
  rw [word] at num
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp member
  have atX : (z.trace.map Stamp.toPacket)[x.rank]? = some x.toPacket := by
    rw [z.checked.index hi,List.getElem?_map,hi]; rfl
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp atX
  have path := z.path
  let l := z.trace.map Stamp.toPacket
  have split : l = l.take x.rank ++ x.toPacket :: l.drop (x.rank+1) := by
    rw [← eq,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  dsimp only [l] at split
  rw [split] at path
  have pass := Balance.at_packet valid init path
  rw [total,num] at pass
  simpa [balance,word] using pass

end Relative

end Lachesis.Exec.Protocol

/-!
## Resolve a phase difference and a seat at a selected packet

The Euclidean remainder is the actual start seat. This also works when
the observed word lags the local count. The subtraction is signed.
-/

namespace Lachesis.Exec.Protocol.Occurrence

variable {Q W A : Type} [DecidableEq W] (t : Occurrence W A) (g : Schedule Q W A)
  (w : W) (test : Packet W A → Int → Nat → Bool)

def relative : Relative Q W A where
  word := w
  tick p := (t.sees p).toNat
  test p z := test p (z / (g.mode w).slots) (z % (g.mode w).slots).toNat

def compare (q : Q) := ((t.relative g w test).balance g).check g q

private theorem parts (p t s j : Nat) (small : j < s) :
    let z := Int.ofNat (p*s+j) - Int.ofNat (t*s)
    z / (s : Int) = (p : Int) - t ∧ (z % (s : Int)).toNat = j := by
  have h : (j : Int) < s := by omega
  have eq : Int.ofNat (p*s+j) - Int.ofNat (t*s) = (j : Int) + ((p : Int) - t) * s := by
    simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul,sub_mul]
    omega
  dsimp only
  rw [eq,Int.add_mul_ediv_right _ _ (by omega),Int.add_mul_emod_self_right,
    Int.ediv_eq_zero_of_lt (by omega) h,Int.emod_eq_of_lt (by omega) h]
  simp

variable {g t w test} {s : Script g} {x : Stamp W A}

theorem compared (ok : ∀ q, t.compare g w test q)
    (mem : x ∈ s.trace) (word : x.word = w) :
    test x.toPacket ((x.phase : Int) - t.time s x.rank) x.start := by
  have h := Relative.mark (r := t.relative g w test) (g := g) ok rfl mem word
  have sm := (s.checked.numbered x mem).1
  rw [word] at sm
  let z := Int.ofNat (x.phase * (g.mode w).slots + x.start) - Int.ofNat (t.time s x.rank * (g.mode w).slots)
  change test x.toPacket (z / (g.mode w).slots) (z % (g.mode w).slots).toNat at h
  obtain ⟨a,b⟩ := parts x.phase (t.time s x.rank) _ _ sm
  dsimp only [z] at h
  rw [a,b] at h
  exact h

end Lachesis.Exec.Protocol.Occurrence

/-!
## Reading a stream of reusable buffers

Count by the waiter's own occurrences. Check the phase of its acquire,
the phase of the release for that use, and the existence of a release
packet in the script. Separately check prior waits at a producer.
Only the acquire numbers use one-based counting.
-/

namespace Lachesis.Exec.Protocol

variable {Q W A : Type} [DecidableEq W] [DecidableEq A]

namespace Occurrence

def takeFrom (w : W) (r : A) : Occurrence W A :=
  ⟨fun p => p.word == w && p.role == r && (p.action matches .wait _)⟩

def giveTo (w : W) (r : A) : Occurrence W A :=
  ⟨fun p => p.word == w && p.role == r && (p.action matches .send ..)⟩

end Occurrence

open Occurrence

namespace Turn

variable (g : Schedule Q W A) (w v : W) (r : A)

/-- A packet projected to a role. The check is separate from its lane membership. -/
def check (q : Q) : Bool :=
  let read := takeFrom w r
  let release := giveTo v r
  read.compare g w (fun p d _ => !(read.sees p) || d == 1) q &&
  read.compare g v (fun p d _ => !(release.sees p) || d == -1) q &&
  release.compare g v (fun p d _ => !(release.sees p) || d == 0) q &&
  read.covers release g q

/-- Check predecessors of a send on w from this role. For any designated
wait stream the number of past waits is the send phase plus an offset. -/
def before (lag : Nat) (q : Q) : Bool :=
  let read := takeFrom v r
  read.compare g w (fun p d _ => !(giveTo w r).sees p || d == -(lag : Int)) q &&
  read.compare g v (fun p d _ => !(read.sees p) || d == ((1 : Int) - lag)) q

variable {g w v r} {s : Script g} {x y : Stamp W A} {lag : Nat}

theorem returned (ok : ∀ q, check g w v r q) (hx : x ∈ s.trace)
    (hit : (takeFrom w r).sees x.toPacket) :
    x.phase = (takeFrom w r).time s x.rank + 1 ∧
    ∃ y ∈ s.trace, (giveTo v r).sees y.toPacket ∧ y.phase + 1 = x.phase ∧ x.rank < y.rank := by
  simp only [check,Bool.and_eq_true] at ok
  have word : x.word = w := by
    simp only [takeFrom,Bool.and_eq_true,beq_iff_eq] at hit
    exact hit.1.1
  have first := compared (fun q => (ok q).1.1.1) hx word
  simp only [hit,Bool.not_true,Bool.false_or,beq_iff_eq] at first
  obtain ⟨y,hy,there,atY⟩ := partner (fun q => (ok q).2) hx hit
  have dest : y.word = v := by
    simp only [giveTo,Bool.and_eq_true,beq_iff_eq] at there
    exact there.1.1
  have prev := compared (fun q => (ok q).1.1.2) hy dest
  have endAt := compared (fun q => (ok q).1.2) hy dest
  simp only [there,Bool.not_true,Bool.false_or,beq_iff_eq] at prev endAt
  refine ⟨by omega,y,hy,there,by omega,?_⟩
  exact (takeFrom w r).earlier s (by omega)

theorem preceding (ok : ∀ q, before g w v r lag q) (hx : x ∈ s.trace)
    (send : (giveTo w r).sees x.toPacket) :
    (takeFrom v r).time s x.rank = x.phase + lag ∧
    (0 < x.phase + lag → ∃ y ∈ s.trace, (takeFrom v r).sees y.toPacket ∧
      y.phase = x.phase ∧ y.rank < x.rank) := by
  simp only [before,Bool.and_eq_true] at ok
  have word : x.word = w := by
    simp only [giveTo,Bool.and_eq_true,beq_iff_eq] at send
    exact send.1.1
  have past := compared (fun q => (ok q).1) hx word
  simp only [send,Bool.not_true,Bool.false_or,beq_iff_eq] at past
  refine ⟨by omega,fun enough => ?_⟩
  obtain ⟨y,hy,rank,hit,atY⟩ := (takeFrom v r).find s
    (show x.phase + lag - 1 < (takeFrom v r).time s x.rank from by omega)
  have dest : y.word = v := by
    simp only [takeFrom,Bool.and_eq_true,beq_iff_eq] at hit
    exact hit.1.1
  have prior := compared (fun q => (ok q).2) hy dest
  simp only [hit,Bool.not_true,Bool.false_or,beq_iff_eq] at prior
  exact ⟨_,hy,hit,by omega,rank⟩

end Turn

end Lachesis.Exec.Protocol
