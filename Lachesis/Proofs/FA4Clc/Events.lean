import Proofs.FA4Clc.Payload
import Proofs.FA4Clc.Scalar
import Proofs.FA4Clc.Matrix.Table

/-!
# Reading an access at its issuing step

An event name selects an access of the thread or one of the
asynchronous units of the record. A data access at a matrix step
can only be in a unit. A scalar access is always in the thread.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {f : Profile ℓ runs} {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {name : E → Name (Thread ℓ) Loc} {e : E} {l : Loc}
  {t : Thread ℓ} {n k j : Nat} {r : StepOut Loc} {s s' : State}

inductive AtStep (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (name : E → Name (Thread ℓ) Loc)
    (e : E) (t : Thread ℓ) (n : Nat) (r : StepOut Loc) : Prop where
  | own {k j : Nat} {a : Access Loc Empty .thread}
      (ev : G.ev e = .own t (t,n) k (.acc a))
      (named : name e = .own t n k j)
      (slot : (r.own[k]?).bind (·[j]?) = some (.acc a))
  | unit {i : E} {u j : Nat} {a : Access Loc E .unit} {b : Access Loc Nat .unit}
      (ev : G.ev e = .unit i a)
      (named : name e = .unit t n u j)
      (slot : (r.unit[u]?).bind (·[j]?) = some b)
      (tag : name i = .own t n 0 u)
      (eq : (⟨a.fp,a.op.mapR name⟩ : Access Loc _ .unit) = ⟨b.fp,b.op.mapR (.unit t n u)⟩)

theorem at_step (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (ni : ¬G.IsInit e) (mem : G.IsMemOp e) :
    ∃ t n r, (runs t)[n]? = some r ∧ AtStep G name e t n r := by
  cases ev : G.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | own t rec k x =>
    obtain ⟨n,j,rfl,tag,get⟩ := Prog.own_name hn ev
    obtain ⟨r,atN,slot⟩ := Option.bind_eq_some_iff.mp get
    cases x with
    | acc => exact ⟨_,_,_,atN,.own ev tag slot⟩
    | _ => simp [Exec.IsMemOp,Exec.Reads,Exec.Writes,Exec.acc?,ev] at mem
  | unit =>
    obtain ⟨_,_,_,_,_,_,tag,atN,slot,key,eq⟩ := Prog.unit_name hn ev
    exact ⟨_,_,_,atN,.unit ev tag slot key eq⟩

theorem AtStep.hit (h : AtStep G name e t n r) (hl : G.In e l) : ¬Misses r l := by
  intro miss
  cases h with
  | own ev _ slot =>
    exact miss.1 slot (by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hl)
  | unit ev _ slot _ eq =>
    apply miss.2 slot
    rw [←(Access.mk.inj eq).1]
    simpa [Exec.In,Exec.fp,ev] using hl

theorem AtStep.outward (h : AtStep G name e t n r) (H : Transfers G f tape win v)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (atN : (runs t)[n]? = some r) (hit : G.In e l) {p : Out.Point}
    (visit : Out.Visit tape win v t n p ((tape t).st n).pc)
    (sent : Out.Sent ℓ d t (Out.choice (ℓ := ℓ) win t) p ((tape t).st n).pc r) :
    Use G name f tape win v e l := by
  cases h with
  | own ev tag slot =>
    exact Use.heap (.inr (Out.own visit sent ev tag slot hit)) hit
  | unit ev named slot tag eq =>
    rcases (H.output t.1).transfer rfl visit sent ev hit hn atN slot named tag eq with read|write
    · exact Use.output read hit
    exact Use.heap (.inr write) hit

private theorem meeting {i : Instr Nat} {x : Nat} {mt : Meet} {op : AsyncOp}
    {u : List (Access Loc Nat .unit)} {next : State} {a : Access Loc Empty .thread}
    (step : tcIssue ((ℓ.prog d).env t) s i x mt op u next = some (r,s'))
    (slot : (r.own[k]?).bind (·[j]?) = some (.acc a)) (hit : l ∈ a.fp) : groupStorage l := by
  rcases tcIssue_cases step with ⟨_,rfl,_⟩|⟨_,rfl,_⟩
  all_goals
    rcases k with _|_|_|k <;> rcases j with _|_|j <;> simp [syncEvs,meetEv] at slot
    all_goals subst a; rw [List.mem_singleton] at hit; subst l; exact .inl rfl

private theorem matrix_own {i : Instr Nat} {a : Access Loc Empty .thread}
    (kind : Matrix.Table.issued i) (step : Took ((ℓ.prog d).env t) s i r s')
    (slot : (r.own[k]?).bind (·[j]?) = some (.acc a)) (hit : l ∈ a.fp) : groupStorage l := by
  cases i <;> try exact (Bool.false_ne_true kind).elim
  all_goals
    obtain ⟨_,step⟩ := step
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq,Prod.mk.injEq] at step
    first
      | obtain ⟨_,_,_,_,_,_,step⟩ := step; exact meeting step slot hit
      | obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := step
        cases k <;> simp at slot
        cases (List.mem_replicate.mp (List.mem_of_getElem? slot)).2

theorem AtStep.matrix (h : AtStep G name e t n r) (H : Transfers G f tape win v)
    (hn : ∀ e, (ℓ.prog d).evAt runs (name e) = some ((G.ev e).mapE name))
    (atN : (runs t)[n]? = some r) (hl : Payload ℓ d l) (hit : G.In e l)
    {mask : Guard Nat} {i : Instr Nat}
    (line : d.body[((tape t).st n).pc]? = some (mask,i))
    (on_ : mask.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (step : Took ((ℓ.prog d).env t) ((tape t).st n) i r s')
    (kind : Matrix.Table.issued i) : Use G name f tape win v e l := by
  cases h with
  | own ev _ slot =>
    exact (hl.localData (matrix_own kind step slot (by simpa [Exec.In,Exec.fp,ev,Ev.fp] using hit))).elim
  | unit ev _ slot tag eq =>
    exact Use.input ((H.stats t.1).input.matrix_touch hn ev atN slot tag eq rfl line on_ kind hit hl.cell) hit

end Lachesis.FA4Clc.Proof
