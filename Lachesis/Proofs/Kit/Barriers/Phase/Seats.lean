import Proofs.Kit.Barriers.Phase.Board

/-!
# The certificate extracted by the finite phase checker

The stamp of a packet has a supply rank, an absolute completed count and
the first seat it contributes. These are proof data. Only the packet's
arguments have to match the projected instructions.
-/

namespace Lachesis.Exec.Protocol

variable {W A : Type}

structure Stamp (W A : Type) extends Packet W A where
  rank : Nat
  phase : Nat
  start : Nat
  deriving DecidableEq, Repr

/-- Charge a packet once for each seat it occupies on this word. -/
def Packet.paid [DecidableEq W] (w : W) (p : Packet W A) : Nat :=
  if w = p.word then
    match p.action with
    | .send n _ => n
    | .wait _ => 0
  else 0

namespace Stamp

def width (x : Stamp W A) : Nat :=
  match x.action with
  | .send n _ => n
  | .wait _ => 0

def covers (x : Stamp W A) (k : Nat) : Prop := x.start ≤ k ∧ k < x.start + x.width

def waits (x : Stamp W A) : Prop := ∃ t, x.action = .wait t

/-- A prior acquire on the same participating role. -/
structure Prior (q x : Stamp W A) : Prop where
  waits : q.waits
  role : q.role = x.role
  before : q.rank < x.rank

/-- A chain follows actual program order to a wait, then the contribution
of one of the packets that wait is required to have seen. -/
inductive Depends (T : List (Stamp W A)) (q : Stamp W A) : Stamp W A → Prop
  | direct {x} (prior : q.Prior x) : Depends T q x
  | via {x y r} (ret : r ∈ T) (prior : r.Prior x)
      (sent : y ∈ T) (nonempty : 0 < y.width)
      (word : y.word = r.word) (phase : y.phase < r.phase)
      (path : Depends T q y) : Depends T q x

/-- The preceding packet on a role. Control and register calculations
between the two packets need not be adjacent in the decoded program. -/
structure Previous (T : List (Stamp W A)) (x q : Stamp W A) : Prop where
  member : x ∈ T
  nonempty : 0 < x.width
  word : x.word = q.word
  role : x.role = q.role
  earlier : x.rank < q.rank
  last : ∀ y ∈ T, y.role = q.role → y.rank < q.rank → y.rank ≤ x.rank

/-- Linear indexing of packet positions by the actual contribution counts.
A wait has no seats but still uses the number of complete phases before it. -/
def Numbered [DecidableEq W] (mode : W → Mode) (T : List (Stamp W A)) : Prop :=
  ∀ x ∈ T, x.start < (mode x.word).slots ∧
    (((T.map Stamp.toPacket).take x.rank).map (Packet.paid x.word)).sum =
      x.phase * (mode x.word).slots + x.start

/-- The obligations supplied to the model's `Plan`. In particular the
last condition makes no promise that a future phase is ever populated. -/
structure Checked (mode : W → Mode) (T : List (Stamp W A)) : Prop where
  index : ∀ {i : Nat} {x : Stamp W A}, T[i]? = some x → x.rank = i
  numbered : ∀ [DecidableEq W], Numbered mode T
  bounds : ∀ {x k}, x ∈ T → x.covers k → k < (mode x.word).slots
  order : ∀ {x y k j}, x ∈ T → y ∈ T → x.covers k → y.covers j →
    x.word = y.word → x.phase = y.phase → k ≤ j → x.rank ≤ y.rank
  update : ∀ {x k}, x ∈ T → x.covers k →
    x.action = .send x.width ((mode x.word).upd k)
  test : ∀ {x t}, x ∈ T → x.action = .wait t →
    t = if (mode x.word).named then none else some (x.phase % 2 == 0)
  named : ∀ {q}, q ∈ T → q.action = .wait none →
    ∃ x, Previous T x q ∧ q.phase = x.phase + 1
  supply : ∀ {x m k}, x ∈ T → x.waits → m < x.phase → k < (mode x.word).slots →
    ∃ y ∈ T, y.word = x.word ∧ y.phase = m ∧ y.covers k ∧ y.rank < x.rank
  floor : ∀ {x j}, x ∈ T → x.waits → (mode x.word).named = false → x.phase = j+2 →
    ∃ q ∈ T, q.word = x.word ∧ q.phase = j+1 ∧ q.Prior x
  reuse : ∀ {x}, x ∈ T → 0 < x.width → 0 < x.phase →
    ∃ q ∈ T, q.word = x.word ∧ q.phase = x.phase ∧ Depends T q x
  guard : ∀ {q}, q ∈ T → q.waits → (mode q.word).named = false →
    (∀ k, k < (mode q.word).slots → ∃ y ∈ T, y.word = q.word ∧ y.phase = q.phase ∧ y.covers k) →
    ∃ x ∈ T, x.word = q.word ∧ x.phase = q.phase ∧ 0 < x.width ∧ Depends T q x

theorem Checked.owner {mode : W → Mode} {T : List (Stamp W A)}
    (C : Checked mode T) {x y k} (hx : x ∈ T) (hy : y ∈ T) (xk : x.covers k) (yk : y.covers k)
    (same : x.word = y.word) (gen : x.phase = y.phase) : x = y := by
  have eq := Nat.le_antisymm (C.order hx hy xk yk same gen le_rfl)
    (C.order hy hx yk xk same.symm gen.symm le_rfl)
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hy
  cases (C.index hi).symm.trans (eq.trans (C.index hj))
  exact Option.some.inj (hi.symm.trans hj)

theorem covers.positive {x : Stamp W A} {k} (h : x.covers k) : 0 < x.width := by
  unfold covers at h
  omega

theorem covers.left {x : Stamp W A} (h : 0 < x.width) : x.covers x.start :=
  ⟨le_rfl, Nat.lt_add_of_pos_right h⟩

end Stamp

end Lachesis.Exec.Protocol

/-!
## Ghost history of a finite board

Keep the exact stamp list and generation counters only in the proof.
A full last packet is treated in two steps, adding the seats and then
advancing one word. No part of the phase check reads this history.
-/

namespace Lachesis.Exec.Protocol

variable {W A : Type} {mode : W → Mode} {x q : Stamp W A} {T U : List (Stamp W A)}

namespace Stamp

theorem Depends.mono (h : Depends T q x) (ext : T ⊆ U) : Depends U q x := by
  induction h with
  | direct hp => exact .direct hp
  | via hr hp hy hn hw hm _ ih => exact .via (ext hr) hp (ext hy) hn hw hm ih

/-- Obligations fixed at issue, stable under extension of the history. -/
structure Issued (mode : W → Mode) (T : List (Stamp W A)) (x : Stamp W A) : Prop where
  seats : ∀ {k}, x.covers k →
    k < (mode x.word).slots ∧ x.action = .send x.width ((mode x.word).upd k)
  test : ∀ {t}, x.action = .wait t →
    t = if (mode x.word).named then none else some (x.phase % 2 == 0)
  supply : x.waits → ∀ {m k}, m < x.phase → k < (mode x.word).slots →
    ∃ y ∈ T, y.word = x.word ∧ y.phase = m ∧ y.covers k ∧ y.rank < x.rank
  floor : x.waits → (mode x.word).named = false → ∀ {j}, x.phase = j+2 →
    ∃ y ∈ T, y.word = x.word ∧ y.phase = j+1 ∧ y.Prior x
  reuse : 0 < x.width → 0 < x.phase →
    ∃ y ∈ T, y.word = x.word ∧ y.phase = x.phase ∧ Depends T y x

theorem Issued.mono (h : Issued mode T x) (ext : T ⊆ U) : Issued mode U x := by
  refine ⟨h.seats,h.test,?_,?_,?_⟩
  · intro hw m k hm hk
    obtain ⟨y,hy,hs⟩ := h.supply hw hm hk
    exact ⟨y,ext hy,hs⟩
  · intro hw hn j hm
    obtain ⟨y,hy,hp⟩ := h.floor hw hn hm
    exact ⟨y,ext hy,hp⟩
  · intro hw hm
    obtain ⟨y,hy,he,hp,hd⟩ := h.reuse hw hm
    exact ⟨y,ext hy,he,hp,hd.mono ext⟩

def Guarded (T : List (Stamp W A)) (q : Stamp W A) : Prop :=
  ∃ x ∈ T, x.word = q.word ∧ x.phase = q.phase ∧ 0 < x.width ∧ Depends T q x

theorem Guarded.mono (h : Guarded T q) (ext : T ⊆ U) : Guarded U q := by
  obtain ⟨x,hx,hw,hm,hn,hp⟩ := h
  exact ⟨x,ext hx,hw,hm,hn,hp.mono ext⟩

end Stamp

structure History (W A : Type) where
  board : Board W A
  log : List (Stamp W A)
  count : W → Nat

namespace History

def empty : History W A := ⟨{}, [], fun _ => 0⟩

variable [DecidableEq W]

def used (s : History W A) (w : W) := (s.board.read w).used

def mark (s : History W A) (p : Packet W A) : Stamp W A :=
  ⟨p, s.log.length, s.count p.word, s.used p.word⟩

def extend (s : History W A) (x : Stamp W A) (b : Board W A) : History W A :=
  ⟨b, s.log ++ [x], s.count⟩

def advance (s : History W A) (w : W) : History W A :=
  ⟨s.board.roll w, s.log, fun u => if u = w then s.count u + 1 else s.count u⟩

/-- For any future send of a knowing role we have a backward path.
A carried path does not require the carrying word to have completed.
A released path does. -/
structure Evidence (s : History W A) (q : Stamp W A) (p : ReturnPath W A) : Prop where
  word : p.word = q.word
  role : p.role = q.role
  current : q.phase = s.count q.word
  known : ∀ a ∈ p.known, ∀ x : Stamp W A, x.role = a → s.log.length ≤ x.rank →
    Stamp.Depends s.log q x
  carried : ∀ w ∈ p.carried, ∃ y ∈ s.log, y.word = w ∧ 0 < y.width ∧
    (w = q.word → y.phase = q.phase) ∧ Stamp.Depends s.log q y
  released : ∀ w ∈ p.released, ∃ y ∈ s.log, y.word = w ∧ 0 < y.width ∧
    y.phase < s.count w ∧ Stamp.Depends s.log q y

/-- Both directions are needed. Any live path proves reuse, and every
outstanding parity wait must be protected before its phase rolls over. -/
structure Paths (mode : W → Mode) (s : History W A) : Prop where
  truePath : ∀ p ∈ s.board.paths, ∃ q ∈ s.log, q.waits ∧ s.Evidence q p
  pending : ∀ q ∈ s.log, q.waits → (mode q.word).named = false →
    Stamp.Guarded s.log q ∨ ∃ p ∈ s.board.paths, s.Evidence q p

structure Align (s : History W A) : Prop where
  first : ∀ w, (s.board.read w).first = true ↔ s.count w = 0
  parity : ∀ w, (s.board.read w).parity = (s.count w % 2 == 0)
  previous : ∀ w j, s.count w = j+2 → ∃ l, (s.board.read w).previous = some l ∧
    ∀ a ∈ l, ∃ q ∈ s.log, q.waits ∧ q.word = w ∧ q.phase = j+1 ∧ q.role = a

/-- The old seats cover precisely the closed phases and the initial
segment below the cursor of the current one. -/
structure Seats (mode : W → Mode) (s : History W A) : Prop where
  index : ∀ {i : Nat} {x : Stamp W A}, s.log[i]? = some x → x.rank = i
  cursor : ∀ w, ((s.log.map Stamp.toPacket).map (Packet.paid w)).sum =
    s.count w * (mode w).slots + s.used w
  numbered : Stamp.Numbered mode s.log
  past : ∀ x ∈ s.log, x.rank < s.log.length ∧ x.phase ≤ s.count x.word
  issued : ∀ x ∈ s.log, Stamp.Issued mode s.log x
  below : ∀ x ∈ s.log, x.phase = s.count x.word → ∀ k, x.covers k → k < s.used x.word
  order : ∀ {x y k j}, x ∈ s.log → y ∈ s.log → x.covers k → y.covers j →
    x.word = y.word → x.phase = y.phase → k ≤ j → x.rank ≤ y.rank
  filled : ∀ w m k, (m < s.count w ∧ k < (mode w).slots) ∨
    (m = s.count w ∧ k < s.used w) → ∃ x ∈ s.log, x.word = w ∧ x.phase = m ∧ x.covers k

structure Links (s : History W A) : Prop where
  held : ∀ t ∈ s.board.tickets, ∃ x ∈ s.log, 0 < x.width ∧ x.word = t.word ∧ x.role = t.role ∧
    x.phase + t.complete.toNat = s.count t.word ∧
    ∀ y ∈ s.log, y.role = t.role → y.rank ≤ x.rank
  named : ∀ {q}, q ∈ s.log → q.action = .wait none →
    ∃ x, Stamp.Previous s.log x q ∧ q.phase = x.phase + 1

structure Valid (mode : W → Mode) (s : History W A) : Prop where
  align : s.Align
  seats : Seats mode s
  paths : Paths mode s
  links : Links s
  room : ∀ w, s.used w < (mode w).slots

variable {s : History W A}

theorem valid_empty (hv : ∀ w, (mode w).Valid) : Valid mode (empty : History W A) := by
  refine ⟨⟨fun _ => by simp [empty,Board.read],fun _ => rfl,?_⟩,?_,?_,?_,?_⟩
  · simp [empty]
  · constructor <;> simp [empty,used,Board.read,Stamp.Numbered]
  · constructor <;> simp [empty]
  · constructor <;> simp [empty]
  · exact fun w => Mode.valid_slots (hv w)

theorem Valid.checked (h : Valid mode s) : Stamp.Checked mode s.log := by
  have B := h.seats
  let ix : DecidableEq W := inferInstance
  have positions : ∀ [DecidableEq W], Stamp.Numbered mode s.log := by
    intro inst
    obtain rfl : ix = inst := Subsingleton.elim _ _
    exact B.numbered
  refine ⟨B.index, positions, fun {_ _} hx hk => ((B.issued _ hx).seats hk).1, B.order,
    fun {_ _} hx hk => ((B.issued _ hx).seats hk).2,
    fun {_ _} hx => (B.issued _ hx).test, h.links.named, fun {_ _ _} hx hw hm hk => (B.issued _ hx).supply hw hm hk,
    fun {_ _} hx hw hn hm => (B.issued _ hx).floor hw hn hm, fun {_} hx => (B.issued _ hx).reuse, ?_⟩
  intro q hq hw hn full
  rcases h.paths.pending q hq hw hn with hg | ⟨p,_,hp⟩
  · exact hg
  obtain ⟨y,hy,hw',hm,hk⟩ := full _ (h.room q.word)
  have hlt := B.below y hy (by rw [hm, hp.current, hw']) _ hk
  rw [hw'] at hlt
  exact (Nat.lt_irrefl _ hlt).elim

end History

end Lachesis.Exec.Protocol

/-! ## Occupying new seats and advancing a full word -/

namespace Lachesis.Exec.Protocol

variable {W A : Type} [DecidableEq W]

namespace Board

@[simp] theorem read_put (s : Board W A) (w u : W) (c : Cursor A) :
    (s.put w c).read u = if u = w then c else s.read u := by
  unfold put read
  by_cases he : u = w
  · subst u
    simp [List.lookup]
  simp only [he, ite_false]
  have hb : (u == w) = false := by simpa using he
  suffices h : (s.cursors.filter (fun e => e.1 != w)).lookup u = s.cursors.lookup u by
    simp [List.lookup, hb, h]
  induction s.cursors with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨v, a⟩ := head
    by_cases h : v = w
    · subst v
      simp [List.lookup, hb, ih]
    simp [List.lookup, h, ih]

@[simp] theorem read_acquire [DecidableEq A] (s : Board W A) (w u : W) (a : A) :
    (s.acquire w a).read u = s.read u := rfl

@[simp] theorem read_post [DecidableEq A] (s : Board W A) (w u : W) (a : A) :
    (s.post w a).read u = s.read u := rfl

theorem read_roll (s : Board W A) (w u : W) :
    (s.roll w).read u = if u = w then
      { parity := !(s.read w).parity, first := false, previous := if (s.read w).first then none else some (s.waiters w) } else s.read u := by
  exact s.read_put w u _

end Board

namespace History

variable {mode : W → Mode} {s : History W A} {x : Stamp W A} {b : Board W A}

section
omit [DecidableEq W]

theorem old : s.log ⊆ (s.extend x b).log := List.subset_append_left _ _

theorem last : x ∈ (s.extend x b).log := List.mem_append_right _ (by simp)

theorem mem_extend {y : Stamp W A} :
    y ∈ (s.extend x b).log ↔ y ∈ s.log ∨ y = x := by simp [History.extend]

end

theorem Align.extend (h : s.Align)
    (c : ∀ w, (b.read w).first = (s.board.read w).first ∧
      (b.read w).parity = (s.board.read w).parity ∧ (b.read w).previous = (s.board.read w).previous) :
    (s.extend x b).Align := by
  refine ⟨fun w => ?_,fun w => ?_,?_⟩
  · simpa only [History.extend, (c w).1] using h.first w
  · simpa only [History.extend, (c w).2.1] using h.parity w
  intro w j hj
  obtain ⟨l,hprev,hl⟩ := h.previous w j hj
  refine ⟨l,(c w).2.2.trans hprev,?_⟩
  intro a ha
  obtain ⟨q,hq,hh⟩ := hl a ha
  exact ⟨q,old hq,hh⟩

theorem Align.advance (h : s.Align) (paths : Paths mode s) (w : W) :
    (s.advance w).Align := by
  constructor
  · intro u
    by_cases hu : u = w
    · subst u
      simp [History.advance,Board.read_roll]
    simpa [History.advance, Board.read_roll, hu] using h.first u
  · intro u
    by_cases hu : u = w
    · subst u
      simp only [History.advance, Board.read_roll, ite_true, h.parity]
      by_cases he : s.count w % 2 = 0
      · simp [he, show (s.count w+1)%2 ≠ 0 by omega]
      simp [he, show (s.count w+1)%2 = 0 by omega]
    simpa [History.advance, Board.read_roll, hu] using h.parity u
  · intro u j he
    by_cases hu : u = w
    · subst u
      have hm : s.count w = j+1 := by simpa [History.advance] using he
      have hn : (s.board.read w).first = false := Bool.eq_false_iff.mpr (fun hf => by
        have := (h.first w).mp hf
        omega)
      refine ⟨s.board.waiters w, by simp [History.advance, Board.read_roll, hn], ?_⟩
      intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      obtain ⟨hp,hw⟩ := List.mem_filter.mp hp
      obtain ⟨q,hq,hwq,ev⟩ := paths.truePath p hp
      have eq := ev.word.symm.trans (eq_of_beq hw)
      exact ⟨q,hq,hwq,eq,by rw [ev.current,eq,hm],ev.role.symm⟩
    simpa [History.advance, Board.read_roll, hu] using
      h.previous u j (by simpa [History.advance,hu] using he)

theorem Seats.extend (h : Seats mode s) (hx : Stamp.Issued mode s.log x)
    (rank : x.rank = s.log.length) (phase : x.phase = s.count x.word)
    (start : x.start = s.used x.word) (room : s.used x.word < (mode x.word).slots)
    (used : ∀ w, (b.read w).used = s.used w + if w = x.word then x.width else 0) :
    Seats mode (s.extend x b) := by
  have top (w : W) : (s.extend x b).used w = s.used w + if w = x.word then x.width else 0 := used w
  constructor
  · intro i y hi
    change (s.log ++ [x])[i]? = some y at hi
    by_cases lt : i < s.log.length
    · rw [List.getElem?_append_left lt] at hi
      exact h.index hi
    rw [List.getElem?_append_right (Nat.le_of_not_lt lt)] at hi
    have he : i = s.log.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      simp only [List.length_singleton] at this
      omega
    subst i
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
    exact hi ▸ rank
  · intro w
    have charge : Packet.paid w x.toPacket = if w = x.word then x.width else 0 := rfl
    simp only [History.extend,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,Nat.add_zero,h.cursor,charge]
    rw [Nat.add_assoc]
    exact congrArg (s.count w * _ + ·) (top w).symm
  · intro y hy
    change y.start < _ ∧ (((s.log ++ [x]).map Stamp.toPacket |>.take y.rank).map _).sum = _
    rw [List.map_append]
    rcases mem_extend.mp hy with hy | rfl
    · rw [List.take_append_of_le_length (by simpa using (h.past y hy).1.le)]
      exact h.numbered y hy
    rw [rank,List.take_append_of_le_length (by simp),List.take_of_length_le (by simp),h.cursor,phase,start]
    exact ⟨room,rfl⟩
  · intro y hy
    have l : (s.extend x b).log.length = s.log.length + 1 := by simp [History.extend]
    rw [l]
    rcases mem_extend.mp hy with hy | rfl
    · exact ⟨Nat.lt_succ_of_lt (h.past y hy).1, (h.past y hy).2⟩
    exact ⟨rank ▸ Nat.lt_succ_self _, le_of_eq phase⟩
  · intro y hy
    rcases mem_extend.mp hy with hy | rfl
    · exact (h.issued y hy).mono old
    exact hx.mono old
  · intro y hy hm k hk
    rw [top]
    rcases mem_extend.mp hy with hy | rfl
    · exact Nat.lt_of_lt_of_le (h.below y hy hm k hk) (Nat.le_add_right ..)
    simpa only [ite_true, ← start] using hk.2
  · intro y z k j hy hz hk hj hw hm le
    rcases mem_extend.mp hy with hy₀ | hy₁ <;> rcases mem_extend.mp hz with hz₀ | hz₁
    · exact h.order hy₀ hz₀ hk hj hw hm le
    · subst z
      exact ((h.past y hy₀).1.le.trans (le_of_eq rank.symm))
    · subst y
      have below := h.below z hz₀ (by rw [← hm,phase,hw]) j hj
      rw [← hw, ← start] at below
      exact (below.not_ge (hk.1.trans le)).elim
    exact le_of_eq (congrArg Stamp.rank (hy₁.trans hz₁.symm))
  · intro w m k hreq
    by_cases prior : (m < s.count w ∧ k < (mode w).slots) ∨ (m = s.count w ∧ k < s.used w)
    · obtain ⟨y,hy,hcov⟩ := h.filled w m k prior
      exact ⟨y,old hy,hcov⟩
    have cur := hreq.resolve_left (fun h => prior (.inl h))
    have he : m = s.count w := cur.1
    have hn : s.used w ≤ k := Nat.le_of_not_gt fun lt => prior (.inr ⟨he,lt⟩)
    have lt := cur.2
    rw [top] at lt
    split at lt
    · rename_i hw
      subst w
      exact ⟨x,last,rfl,phase.trans he.symm,by rw [Stamp.covers,start]; exact ⟨hn,lt⟩⟩
    omega

theorem Seats.advance (h : Seats mode s) (w : W) (full : s.used w = (mode w).slots) :
    Seats mode (s.advance w) := by
  refine ⟨h.index,?_,h.numbered,?_,h.issued,?_,h.order,?_⟩
  · intro u
    by_cases eq : u = w
    · subst u
      simp only [History.advance,used,Board.read_roll,ite_true,Nat.add_zero,Nat.succ_mul]
      simpa [full] using h.cursor w
    simpa [History.advance,eq,used,Board.read_roll] using h.cursor u
  · intro x hx
    obtain ⟨hr,hm⟩ := h.past x hx
    refine ⟨hr,hm.trans ?_⟩
    simp only [History.advance]
    split <;> omega
  · intro x hx hm k hk
    by_cases he : x.word = w
    · have hle := (h.past x hx).2
      simp only [History.advance, ite_eq_left he] at hm
      omega
    simpa [used, History.advance, Board.read_roll, he] using h.below x hx
      (by simpa [History.advance,he] using hm) k hk
  intro u m k hreq
  apply h.filled
  by_cases hu : u = w
  · subst u
    simp [History.advance, used, Board.read_roll] at hreq
    rw [full]
    omega
  simpa [History.advance, used, Board.read_roll, hu] using hreq

end History

end Lachesis.Exec.Protocol
