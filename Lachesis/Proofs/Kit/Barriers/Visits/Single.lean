import Proofs.Kit.Barriers.Program.WatchProof
import Proofs.Kit.Barriers.Wait.Minimal

/-!
# A cut that no taken branch crosses

An ordinary step advances by one. Check just the taken branches
and exits. Any visit beyond the cut then witnesses an earlier visit
to the cut, unique even for an incomplete run.
-/

namespace Lachesis.Flow.Barriers

open Front

def jumps : Instr Nat → Bool
  | .bra .. | .exit => true
  | _ => false

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  {x : Tape e rs} {q i j : Nat}

/-- The thread crosses q exactly by executing it. -/
def Single (x : Tape e rs) (q : Nat) :=
  ∀ {i}, i < rs.length → (x.st (i+1)).fault = false →
    (q < (x.st (i+1)).pc ↔ q ≤ (x.st i).pc)

theorem single [DecidableEq L] (supports : ∀ {g z}, (g,z) ∈ e.code → ∃ u, uses z = some u)
    (ok : ∀ {i g z}, i < rs.length → e.code[(x.st i).pc]? = some (g,z) →
      Guard.eval e (x.st i) g = some true → jumps z →
      (q < dest e.code.length (x.st i).pc z ↔ q ≤ (x.st i).pc)) : Single x q := by
  intro i lt live
  have step := x.step (List.getElem?_eq_getElem lt)
  obtain ⟨_,g,z,line,facts⟩ := Warp.stepFacts step
  have pc := facts.pc live
  obtain ⟨_,good⟩ := supports (List.mem_of_getElem? line)
  unfold Valid at step
  rw [line] at step
  rcases post_of_step step with ⟨take,_⟩|⟨_,_,adv⟩
  · rw [dest_of_next good take pc]
    by_cases jump : jumps z
    · exact ok lt line take jump
    have ordinary : ∀ n p, dest n p z = p+1 := by
      intro n p
      cases z <;> first | rfl | exact (jump rfl).elim
    rw [ordinary]
    exact Nat.lt_succ_iff
  rw [adv]
  exact Nat.lt_succ_iff

variable (h : Single x q)
include h

theorem Single.later (eq : (x.st i).pc = q) (lt : i < j) (bound : j ≤ rs.length)
    (live : (x.st j).fault = false) : q < (x.st j).pc := by
  induction j with
  | zero => omega
  | succ j ih =>
    apply (h bound live).mpr
    rcases (Nat.le_of_lt_succ lt).eq_or_lt with f|f
    · subst j; exact eq.ge
    exact (ih f (Nat.le_of_lt bound) (x.fault_free bound)).le

theorem Single.once (p : (x.st i).pc = q) (r : (x.st j).pc = q)
    (hi : i < rs.length) (hj : j < rs.length) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (r.le.not_gt (h.later p lt hj.le (x.fault_free hj))).elim
  · exact eq
  exact (p.le.not_gt (h.later r gt hi.le (x.fault_free hi))).elim

theorem Single.before (entry : e.entry ≤ q) (past : q < (x.st i).pc) (lim : i ≤ rs.length)
    (live : (x.st i).fault = false) :
    ∃ j, j < i ∧ (x.st j).pc = q ∧ (x.st (j+1)).fault = false := by
  induction i with
  | zero =>
    rw [x.start] at past
    exact (entry.not_gt past).elim
  | succ i ih =>
    have before := (h lim live).mp past
    rcases before.eq_or_lt with eq | lt
    · exact ⟨i,Nat.lt_succ_self _,eq.symm,live⟩
    obtain ⟨n,b,hp,ok⟩ := ih lt (Nat.le_of_lt lim) (x.fault_free lim)
    exact ⟨n,Nat.lt_succ_of_lt b,hp,ok⟩

theorem Single.passed [DecidableEq L] (entry : e.entry ≤ q) (hp : q < e.code.length) (exit : Exited e (x.st rs.length)) :
    ∃ j, j < rs.length ∧ (x.st j).pc = q ∧ (x.st (j+1)).fault = false :=
  h.before entry (hp.trans_le (List.getElem?_eq_none_iff.mp exit)) le_rfl (x.until_exit exit)

end Lachesis.Flow.Barriers

/-!
## A mandatory site on every exiting lane in a role

A taken jump never crosses the site, in either direction. On a
prefix the site is reached at most once. Branch conditions need
only be known when the jump would violate that rule.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol Front

structure Station where
  site : Nat → Nat
  wanted : Instr Nat → Bool

namespace Station

variable (a : Station)

def watch (n : Nat) : Watch where
  sources z := if a.wanted z || jumps z then some [] else none
  allow role pc l _ :=
    let q := a.site role
    (!a.wanted l.2 || pc == q) && decide (q < dest n pc l.2 ↔ q ≤ pc)

def check {Q : Type} (s : Description Q) (code : List Line) (fuel n : Nat) : Bool :=
  ((List.range s.crew.roles).all fun r => code[a.site r]?.any fun z =>
      z.1.isNone && a.wanted z.2) &&
    (a.watch code.length).sweep s.crew code fuel s.control n

variable {Q : Type} [DecidableEq Q] {s : Description Q} {ℓ : KLaunch} {d : KDecoded}
  {v : String} {finish : Q} {sched : Schedule Q LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j : Nat} {g : Guard Nat} {z : Instr Nat}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}

def atThread (t : Fin ℓ.nctas × Fin ℓ.nthreads) := a.site (t.2.val/32)

structure Required (a : Station) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) : Prop where
  line : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ z, d.body[a.atThread t]? = some (none,z) ∧ a.wanted z
  only : ∀ {t i g z}, i < (runs t).length → d.body[((tape t).st i).pc]? = some (g,z) →
    g.eval ((ℓ.prog d).env t) ((tape t).st i) = some true →
    a.wanted z → ((tape t).st i).pc = a.atThread t
  next : ∀ t, Single (tape t) (a.atThread t)

variable {a}

theorem required {fuel n} (check : a.check s d.body fuel n) (block : Blocks s d ℓ v finish)
    (ready : s.Evidence d sched) (hr : (ℓ.prog d).Runs runs) : a.Required tape := by
  obtain ⟨lines,test⟩ := Bool.and_eq_true_iff.mp check
  have per : (a.watch d.body.length).Passes tape := (Watch.certified test).passes (tape := tape) block ready hr
  have use {t i g z} (lt : i < (runs t).length) (line : d.body[((tape t).st i).pc]? = some (g,z))
      (take : Guard.eval ((ℓ.prog d).env t) ((tape t).st i) g = some true)
      (want : a.wanted z ∨ jumps z) :
      (a.wanted z → ((tape t).st i).pc = a.atThread t) ∧
      (a.atThread t < dest d.body.length ((tape t).st i).pc z ↔ a.atThread t ≤ ((tape t).st i).pc) := by
    have active : ((a.watch d.body.length).request z).isNone = false := by
      unfold Watch.request
      split <;> simp [watch]
      exact want
    obtain ⟨_,_,h⟩ := per lt line take active
    obtain ⟨loc,go⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨fun hit => ?_,of_decide_eq_true go⟩
    simpa [atThread,hit] using loc
  refine ⟨?_,fun lt line take want => (use lt line take (.inl want)).1 want,?_⟩
  · intro t
    have good := List.all_eq_true.mp lines _ (List.mem_range.mpr (block.bounds t).1)
    change (d.body[a.atThread t]?.any fun z => z.1.isNone && a.wanted z.2) = true at good
    cases line : d.body[a.atThread t]? with
    | none => simp [line] at good
    | some x =>
      rcases x with ⟨g,z⟩
      simp [line] at good
      exact ⟨z,by rw [good.1],good.2⟩
  intro t
  apply single ready.supports
  intro i g z lt line take jump
  exact (use lt line take (.inr jump)).2

variable (h : a.Required tape)
include h

theorem Required.once (p : ((tape t).st i).pc = a.atThread t)
    (q : ((tape t).st j).pc = a.atThread t) (hi : i < (runs t).length) (hj : j < (runs t).length) :
    i = j := by
  exact Single.once (h.next t) p q hi hj

theorem Required.reached (exit : Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)) :
    ∃ i, i < (runs t).length ∧ ((tape t).st i).pc = a.atThread t ∧
      ((tape t).st (i+1)).fault = false := by
  obtain ⟨z,line,_⟩ := h.line t
  exact Single.passed (h.next t) (Nat.zero_le _) (List.getElem?_eq_some_iff.mp line).1 exit

end Station

end Lachesis.Flow.Barriers
