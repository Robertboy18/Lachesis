import Proofs.Kit.Protocol.Plan

/-!
# Check the projections of a barrier schedule

One packet covers a set of lanes with identical preceding waits. For instance,
there can be one unit arrival per lane, or one completion by the elected lane.
The projection proof supplies the actual update, the number of seats, and
the participation argument. A named sync has an arrival and a separate wait.

A check order is a supply rank. Cross-role execution order comes only from
acquiring a completed phase. No absolute iteration or phase occurs in the
finite state.
-/

namespace Lachesis.Exec.Protocol

/-- The Bool is the PTX parity operand. A named wait uses the phase of
its own arrival instead. -/
inductive Action where
  | send (copies : Nat) (update : Upd)
  | wait (parity : Option Bool)
  deriving DecidableEq, Repr

structure Packet (W A : Type) where
  word : W
  role : A
  action : Action
  deriving DecidableEq, Repr

/-- Roles that waited in the previous generation are needed for the
lower bound. At counts zero and one the lower bound is automatic. -/
structure Cursor (A : Type) where
  used : Nat := 0
  parity : Bool := true
  first : Bool := true
  previous : Option (List A) := none
  deriving DecidableEq, Repr

/-- One outstanding obligation per parity wait. A role knows the wait
directly or by acquiring another word. A contribution carries it, and
completion makes that evidence available to later acquirers. -/
structure ReturnPath (W A : Type) where
  word : W
  role : A
  known : Finset A
  carried : Finset W := ∅
  released : Finset W := ∅
  deriving DecidableEq

/-- A named sync takes its phase from its own arrival. Keep the last
post of a role until its next action or a second rollover of the word. -/
structure Ticket (W A : Type) where
  word : W
  role : A
  complete : Bool
  deriving DecidableEq

structure Board (W A : Type) where
  cursors : List (W × Cursor A) := []
  paths : List (ReturnPath W A) := []
  tickets : List (Ticket W A) := []
  deriving DecidableEq

variable {W A : Type} [DecidableEq W] [DecidableEq A]

def ReturnPath.learn (p : ReturnPath W A) (w : W) (a : A) : ReturnPath W A :=
  { p with known := if w ∈ p.released then insert a p.known else p.known }

def ReturnPath.carry (p : ReturnPath W A) (w : W) (a : A) : ReturnPath W A :=
  { p with carried := if a ∈ p.known then insert w p.carried else p.carried }

def ReturnPath.publish (p : ReturnPath W A) (w : W) : ReturnPath W A :=
  { p with released := if w ∈ p.carried then insert w p.released else p.released }

namespace Board

def read (s : Board W A) (w : W) : Cursor A :=
  ((s.cursors.lookup w).getD {})

def put (s : Board W A) (w : W) (c : Cursor A) : Board W A :=
  { s with cursors := (w,c) :: s.cursors.filter (fun e => e.1 != w) }

def waiters (s : Board W A) (w : W) : List A :=
  (s.paths.filter fun p => p.word == w).map (·.role)

def forget (s : Board W A) (a : A) := s.tickets.filter (fun t => t.role != a)

def acquire (s : Board W A) (w : W) (a : A) : Board W A :=
  { s with paths := ⟨w,a,{a},∅,∅⟩ :: s.paths.map (·.learn w a), tickets := s.forget a }

def post (s : Board W A) (w : W) (a : A) : Board W A :=
  { s with paths := s.paths.map (·.carry w a), tickets := ⟨w,a,false⟩ :: s.forget a }

def roll (s : Board W A) (w : W) : Board W A :=
  let c := s.read w
  let next : Cursor A :=
    { parity := !c.parity, first := false, previous := if c.first then none else some (s.waiters w) }
  { s.put w next with
    paths := (s.paths.filter (fun p => p.word != w)).map (·.publish w)
    tickets := s.tickets.filterMap fun t =>
      if t.word = w then (if t.complete then none else some {t with complete := true})
      else some t }

/-- If the next phase can be filled, every outstanding parity wait on this
word must guard at least one of its contributing packets. A named wait
tests a monotone condition and needs no upper bound. -/
def guarded (s : Board W A) (w : W) : Bool :=
  s.paths.all fun p => p.word != w || decide (w ∈ p.carried)

def reused (s : Board W A) (w : W) (a : A) : Bool :=
  (s.read w).first || s.paths.any fun p => p.word == w && decide (a ∈ p.known)

def mayWait (s : Board W A) (m : Mode) (w : W) (a : A) (t : Option Bool) : Bool :=
  if m.named then t.isNone && decide (⟨w,a,true⟩ ∈ s.tickets)
  else t == some (s.read w).parity && (s.read w).previous.all (fun l => a ∈ l)

def maySend (mode : W → Mode) (s : Board W A) (w : W) (a : A) (n : Nat) (u : Upd) : Bool :=
  let pos := (s.read w).used
  0 < n && pos+n ≤ (mode w).slots && s.reused w a &&
    (List.range n).all (fun j => (mode w).upd (pos+j) == u)

def occupy (s : Board W A) (w : W) (a : A) (n : Nat) : Board W A :=
  let c := s.read w
  (s.post w a).put w { c with used := c.used + n }

def step (mode : W → Mode) (s : Board W A) (p : Packet W A) : Option (Board W A) :=
  let w := p.word
  match p.action with
  | .wait t =>
    if s.mayWait (mode w) w p.role t then some (s.acquire w p.role) else none
  | .send n u =>
    if s.maySend mode w p.role n u then
      let b := s.occupy w p.role n
      if (s.read w).used + n = (mode w).slots then
        if (mode w).named || b.guarded w then some (b.roll w) else none
      else some b
    else none

def run (mode : W → Mode) (s : Board W A) (code : List (Packet W A)) : Option (Board W A) :=
  code.foldlM (step mode) s

theorem run_append (mode : W → Mode) (s : Board W A) (l r : List (Packet W A)) :
    run mode s (l ++ r) = (run mode s l).bind (fun t => run mode t r) := by
  simp [run, List.foldlM_append, bind, Option.bind]

end Board

/-- The control state is the finite part of a cut. The proof supplies
all outgoing cases, including a possible tail instead of a back edge. -/
structure Schedule (Q W A : Type) where
  mode : W → Mode
  start : Q
  out : Q → List (List (Packet W A) × Q)

namespace Schedule

variable {Q : Type} (d : Schedule Q W A)

/-- Finite prefixes, with no bound on the number of traversals. -/
inductive Path : Q → List (Packet W A) → Prop where
  | stop (q) : Path q []
  | more {q l q' rest} (edge : (l,q') ∈ d.out q) (tail : Path q' rest) : Path q (l ++ rest)

variable [DecidableEq Q]

/-- Collect successors. The worklist is untrusted. -/
def successors (z : Q × Board W A) : List (Q × Board W A) :=
  (d.out z.1).filterMap fun (l,q) =>
    (Board.run d.mode z.2 l).map fun s => (q,s)

def visit (g : Schedule Q W A) : Nat → List (Q × Board W A) → List (Q × Board W A) → List (Q × Board W A)
  | 0, seen, _ => seen
  | _+1, seen, [] => seen
  | fuel+1, seen, z :: todo =>
    if z ∈ seen then visit g fuel seen todo
    else visit g fuel (z :: seen) (g.successors z ++ todo)

/-- Check the inductive invariant independently, including edges for which
search found no successor. Membership compares all outstanding obligations. -/
def closed (S : List (Q × Board W A)) : Bool :=
  decide ((d.start,{}) ∈ S) && S.all fun z =>
    (d.out z.1).all fun (l,q) =>
      ((Board.run d.mode z.2 l).any fun s => decide ((q,s) ∈ S))

def accept (fuel : Nat) : Bool :=
  d.closed (d.visit fuel [] [(d.start,{})])

theorem closed_path {S : List (Q × Board W A)} (ok : d.closed S) {q l}
    (h : d.Path q l) {s} (mem : (q,s) ∈ S) :
    ∃ t, Board.run d.mode s l = some t := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true] at ok
  induction h generalizing s with
  | stop => exact ⟨_, rfl⟩
  | @more q l q' rest edge _ ih =>
    have he := ok.2 (q,s) mem (l,q') edge
    change ((Board.run d.mode s l).any fun t => decide ((q',t) ∈ S)) = true at he
    cases hx : Board.run d.mode s l with
    | none => simp [hx] at he
    | some t =>
      have hm : (q',t) ∈ S := by simpa [hx] using he
      rw [Board.run_append, hx]
      exact ih hm

theorem accepted_path {fuel : Nat} (ok : d.accept fuel) {l} (h : d.Path d.start l) :
    ∃ t, Board.run d.mode {} l = some t :=
  d.closed_path ok h (by
    simp only [accept, closed, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ok.1)

end Schedule

end Lachesis.Exec.Protocol

/-! ## Words of one block and its contributions seen from one lane -/

namespace Lachesis.Exec.Protocol

inductive LocalWord
  | mb (offset : Nat)
  | bar (id : Nat)
  deriving DecidableEq, Repr

/-- The operand of a single instruction in one thread. A named sync
contributes a seat and waits in the same instruction. -/
inductive Pulse
  | init (offset count : Nat)
  | post (word : LocalWord) (u : Upd)
  | wait (word : LocalWord) (test : Option Bool)
  deriving DecidableEq, Repr

/-- A caller chooses the number of contributions of this lane. Its sum over
participants must equal the packet width. Waits here apply to the whole role. -/
def project (code : List (Packet LocalWord Nat)) (role : Nat)
    (seats : LocalWord → Nat → Upd → Nat) : List Pulse :=
  code.flatMap fun p =>
    if p.role != role then [] else
    match p.action with
    | .send n u => List.replicate (seats p.word n u) (.post p.word u)
    | .wait t => [.wait p.word t]

end Lachesis.Exec.Protocol
