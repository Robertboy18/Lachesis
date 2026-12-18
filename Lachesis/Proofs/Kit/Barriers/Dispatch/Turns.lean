import Proofs.Kit.Barriers.Dispatch.Monitor

/-!
# Mailbox turns on a lane

The number of full waits determines both parity bits. Between two full
waits the lane can acknowledge at most once. The sender can then clear
the slot and send at most once. Changing the late flag does not restart
either sequence.
-/

namespace Lachesis.Flow.Barriers.Mailbox

structure Turns (m : Monitor) (role : Nat) (win : Bool) (n : Nat)
    (q : Nat → Cursor) (a : Nat → Signal) : Prop where
  start : q 0 = {}
  step : ∀ i < n, m.permits role win (q i) (a i) ∧
    ∃ late, q (i+1) = { (q i).after (a i) with late := late }

namespace Turns

def count (a : Nat → Signal) : Nat → Nat
  | 0 => 0
  | i+1 => count a i + (a i == .wait true).toNat

theorem count_mono (a : Nat → Signal) : Monotone (count a) :=
  monotone_nat_of_le_succ fun i => by rw [count]; exact Nat.le_add_right _ _

variable {m : Monitor} {role n i j k : Nat} {win f : Bool} {q : Nat → Cursor} {a : Nat → Signal}

theorem count_wait (h : a i = .wait f) : count a (i+1) = count a i + f.toNat := by
  rw [count,h]
  cases f <;> rfl

theorem prior (lt : j < count a i) : ∃ k < i, a k = .wait true ∧ count a k = j := by
  induction i with
  | zero => simp [count] at lt
  | succ i ih =>
    by_cases before : j < count a i
    · obtain ⟨k,hk,act,eq⟩ := ih before
      exact ⟨k,Nat.lt_succ_of_lt hk,act,eq⟩
    rw [count] at lt
    cases h : a i == .wait true with
    | false => rw [h] at lt; exact (before lt).elim
    | true =>
      rw [h,Bool.toNat_true] at lt
      exact ⟨i,Nat.lt_succ_self _,beq_iff_eq.mp h,by omega⟩

private theorem stays {x : Cursor} {s : Signal} (ok : m.permits role win x s) (no : s ≠ .wait true) :
    (x.stage = .sent → (x.after s).stage = .sent) ∧
    ((x.after s).stage = .due → x.stage = .due) := by
  cases s with
  | init b => cases b <;> exact ⟨id,id⟩
  | wait b =>
    cases b
    · have idle : role = m.sender ∧ x.stage = .idle := by simpa [Monitor.permits] using ok
      simp [Cursor.after,idle.2]
    contradiction
  | ack =>
    have due : x.stage = .due := by simpa [Monitor.permits] using ok
    simp [Cursor.after,due]
  | _ => simp [Cursor.after]

variable (T : Turns m role win n q a)
include T

private theorem flags (hi : i ≤ n) :
    ((q i).first = true ↔ count a i = 0) ∧ ((q i).odd = true ↔ count a i % 2 = 1) := by
  induction i with
  | zero => simp [T.start,count]
  | succ i ih =>
    obtain ⟨_,late,next⟩ := T.step i hi
    obtain ⟨first,odd⟩ := ih (Nat.le_of_lt hi)
    rw [next,count]
    cases a i with
    | init b => cases b <;> exact ⟨first,odd⟩
    | wait b =>
      cases b
      · exact ⟨first,odd⟩
      change (false = true ↔ count a i + 1 = 0) ∧ ((!(q i).odd) = true ↔ (count a i + 1) % 2 = 1)
      cases parity : (q i).odd <;> simp [parity] at odd ⊢ <;> omega
    | _ => exact ⟨first,odd⟩

theorem first (hi : i ≤ n) : (q i).first = true ↔ count a i = 0 := (T.flags hi).1

theorem odd (hi : i ≤ n) : (q i).odd = true ↔ count a i % 2 = 1 := (T.flags hi).2

private theorem initialized (hj : j ≤ n) (lt : i < j) (init : a i = .init f) :
    (if f then (q j).initFull else (q j).initEmpty) = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    obtain ⟨_,late,next⟩ := T.step j hj
    rw [next]
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl | earlier
    · rw [init]
      cases f <;> rfl
    have old := ih (Nat.le_of_lt hj) earlier
    cases a j with
    | init b => cases f <;> cases b <;> first | rfl | exact old
    | wait b => cases b <;> exact old
    | _ => exact old

theorem init_unique (hi : i < n) (hj : j < n) (ai : a i = .init f) (aj : a j = .init f) : i = j := by
  have no {i j} (hj : j < n) (ai : a i = .init f) (aj : a j = .init f) (lt : i < j) : False := by
    have ok := (T.step j hj).1
    simp [aj,Monitor.permits,T.initialized hj.le lt ai] at ok
  exact le_antisymm (le_of_not_gt (no hi aj ai)) (le_of_not_gt (no hj ai aj))

/-- Within one turn, sent persists forward and due persists backward. -/
private theorem interval (le : i ≤ j) (hj : j ≤ n) (eq : count a i = count a j) :
    ((q i).stage = .sent → (q j).stage = .sent) ∧
    ((q j).stage = .due → (q i).stage = .due) := by
  induction le with
  | refl => exact ⟨id,id⟩
  | @step j le ih =>
    have same := (count_mono a le).antisymm ((count_mono a (Nat.le_succ j)).trans_eq eq.symm)
    have no : a j ≠ .wait true := by
      intro wait
      have more : count a (j+1) = count a j + 1 := count_wait wait
      exact (Nat.lt_succ_self (count a j)).ne (same.symm.trans (eq.trans more))
    obtain ⟨sent,due⟩ := ih (Nat.le_of_lt hj) same
    obtain ⟨ok,late,next⟩ := T.step j hj
    obtain ⟨forward,back⟩ := stays ok no
    rw [next]
    exact ⟨forward ∘ sent,due ∘ back⟩

private theorem cleared (hi : i < n) (send : a i = .send) : (q i).stage = .cleared := by
  have ok := (T.step i hi).1
  simp only [send,Monitor.permits,Bool.and_eq_true,beq_iff_eq] at ok
  exact ok.2

private theorem due (hi : i < n) (ack : a i = .ack) : (q i).stage = .due := by
  simpa [ack,Monitor.permits] using (T.step i hi).1

private theorem once (hj : j < n) (eq : count a i = count a j) (lt : i < j) :
    ¬(a i = .send ∧ a j = .send ∨ a i = .ack ∧ a j = .ack) := by
  have same : count a (i+1) = count a j :=
    (count_mono a lt).antisymm (eq.ge.trans (count_mono a (Nat.le_succ i)))
  obtain ⟨sent,due⟩ := T.interval lt hj.le same
  obtain ⟨_,late,next⟩ := T.step i (lt.trans hj)
  rintro (⟨x,y⟩ | ⟨x,y⟩)
  · have conflict := sent (by rw [next,x]; rfl)
    rw [T.cleared hj y] at conflict
    contradiction
  have conflict := due (T.due hj y)
  rw [next,x] at conflict
  contradiction

theorem send_unique (hi : i < n) (hj : j < n) (ai : a i = .send) (aj : a j = .send)
    (eq : count a i = count a j) : i = j :=
  le_antisymm (le_of_not_gt fun lt => T.once hi eq.symm lt (.inl ⟨aj,ai⟩))
    (le_of_not_gt fun lt => T.once hj eq lt (.inl ⟨ai,aj⟩))

theorem ack_unique (hi : i < n) (hj : j < n) (ai : a i = .ack) (aj : a j = .ack)
    (eq : count a i = count a j) : i = j :=
  le_antisymm (le_of_not_gt fun lt => T.once hi eq.symm lt (.inr ⟨aj,ai⟩))
    (le_of_not_gt fun lt => T.once hj eq lt (.inr ⟨ai,aj⟩))

theorem ack_pos (hi : i < n) (ack : a i = .ack) : 0 < count a i := by
  apply Nat.pos_of_ne_zero
  intro zero
  have impossible := (T.interval (Nat.zero_le i) hi.le zero.symm).2 (T.due hi ack)
  rw [T.start] at impossible
  contradiction

private theorem opened (hi : i ≤ n) (active : (q i).stage = .cleared ∨ (q i).stage = .sent) :
    ∃ k < i, a k = .wait false ∧ count a k = count a i := by
  induction i with
  | zero => simp [T.start] at active
  | succ i ih =>
    obtain ⟨_,late,next⟩ := T.step i hi
    by_cases wait : a i = .wait false
    · exact ⟨i,Nat.lt_succ_self _,wait,(count_wait wait).symm⟩
    have old : ((q i).stage = .cleared ∨ (q i).stage = .sent) ∧ count a i = count a (i+1) := by
      rw [count]
      rw [next] at active
      cases h : a i <;> rw [h] at active
      case init b => cases b <;> exact ⟨active,rfl⟩
      case send => exact ⟨.inl (T.cleared hi h),rfl⟩
      case wait b => cases b <;> first | contradiction | simp [Cursor.after] at active
      case ack => simp [Cursor.after] at active
      all_goals exact ⟨active,rfl⟩
    obtain ⟨k,hk,empty,eq⟩ := ih (Nat.le_of_lt hi) old.1
    exact ⟨k,Nat.lt_succ_of_lt hk,empty,eq.trans old.2⟩

/-- The sending role cleared every previous slot, and the current one
as well when the instruction under consideration sends a reply. -/
theorem prior_empty (sender : role = m.sender) (hi : i < n)
    (hj : j < count a i ∨ j = count a i ∧ a i = .send) :
    ∃ k < i, a k = .wait false ∧ count a k = j := by
  rcases hj with lt | ⟨rfl,send⟩
  · obtain ⟨p,hp,wait,eq⟩ := prior lt
    have active : (q p).stage = .cleared ∨ (q p).stage = .sent := by
      simpa [wait,Monitor.permits,sender] using (T.step p (hp.trans hi)).1
    obtain ⟨k,hk,empty,level⟩ := T.opened (hp.trans hi).le active
    exact ⟨k,hk.trans hp,empty,level.trans eq⟩
  exact T.opened hi.le (.inl (T.cleared hi send))

/-- A cut where no acknowledgment is due cannot lie strictly after
the acquiring wait and at or before its acknowledgment. -/
theorem before_ack (hi : i < n) (jk : j ≤ k) (ki : k ≤ i)
    (wait : a j = .wait true) (eq : count a i = count a j + 1)
    (ack : a i = .ack) (clear : (q k).stage ≠ .due) : k = j := by
  by_contra ne
  have after : count a (j+1) = count a i := (count_wait wait).trans eq.symm
  have lt := jk.lt_of_ne (fun e => ne e.symm)
  have same := (count_mono a ki).antisymm (after.ge.trans (count_mono a lt))
  exact clear ((T.interval ki hi.le same).2 (T.due hi ack))

#print axioms prior_empty
#print axioms before_ack
end Turns
end Lachesis.Flow.Barriers.Mailbox
