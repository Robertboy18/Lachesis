import Proofs.Kit.Barriers.Dispatch.Closure
import Proofs.Kit.Flow.Retire

/-! # What is known at an enabled instruction on a checked path -/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Front Prog

variable {m : Monitor} {role : Nat} {d : KDecoded} {p : Program} {inp : Inputs}
  {states : Graph} {q : Cursor} {s : State} {v : Site} {g : Guard Nat} {i : Instr Nat}
  {h : Head} {a : Signal} {e : Env Nat Loc} {b : Bank}

theorem inactive_line (check : Closed m d p inp role states)
    (hi : d.body[s.pc]? = some (g,i)) (hs : p.sites[s.pc]? = some v) (off : v.active = false) :
    m.boundary i = false ∧ Writers.inputs i = [] := by
  have none : (m.watch.request i).isNone := by simpa [off] using check.ready.active hi hs
  unfold Watch.request at none
  split at none
  · contradiction
  simp only [watch] at none
  split at none
  · contradiction
  rename_i no
  simp only [Bool.or_eq_true,Bool.not_eq_true',not_or,Bool.not_eq_true] at no
  simpa using And.intro no.1.2 no.1.1

theorem inspect_on (ok : m.inspect p inp role h q g i = some a)
    (on : branch h.resume g ≠ some false) :
    (m.boundary i → q.stage ≠ .due) ∧
    m.signal q (g,i) (constant inp h.resume) = some a ∧ m.permits role inp.elected q a := by
  have ne : (branch h.resume g == some false) = false := by simp [on]
  unfold inspect at ok
  simp only [ne,Bool.false_eq_true,ite_false] at ok
  split_ifs at ok <;> simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq,Option.guard_eq_some',Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at ok
  all_goals grind

theorem signal_eq (hw : inp.window = e.window) (hb : Holds (fun _ => 0) b s)
    (step : m.signal q (g,i) (constant inp b) = some a) :
    m.signal q (g,i) (s.val e) = some a := by
  unfold signal at *
  obtain ⟨vs,hv,rest⟩ := Option.bind_eq_some_iff.mp step
  refine Option.bind_eq_some_iff.mpr ⟨_,constants_eq hw hb hv,?_⟩
  split at rest <;> simp only [*,ite_true] at *
  obtain ⟨args,ha,ok⟩ := Option.bind_eq_some_iff.mp rest
  exact Option.bind_eq_some_iff.mpr ⟨_,constants_eq hw hb ha,ok⟩

theorem Closed.enabled (check : Closed m d p inp role states) (reach : Reached p states s q)
    (line : d.body[s.pc]? = some (g,i)) (on : g.eval e s = some true) (bound : m.boundary i) :
    ∃ h : Head, ∃ a, h.pc = s.pc ∧ Holds (fun _ => 0) h.resume s ∧
      (∀ q', (q',h) ∈ states → Reached p states s q') ∧
      m.inspect p inp role h q g i = some a ∧ branch h.resume g ≠ some false ∧
      ∀ y ∈ m.options p inp h q g i a, y ∈ states := by
  obtain ⟨v,hs⟩ := check.ready.site (s := s) (e := {e with code := d.body}) line
  have active : v.active := Bool.eq_true_of_not_eq_false fun off =>
    Bool.false_ne_true ((inactive_line check line hs off).1.symm.trans bound)
  obtain ⟨h,a,pc,hb,retag,ins,more⟩ := check.here reach line hs active
  exact ⟨h,a,pc,hb,retag,ins,(fun no => by cases (hb.branch e no).symm.trans on),more⟩

theorem Closed.resume (check : Closed m d p inp role states) (reach : Reached p states s q)
    (line : d.body[s.pc]? = some (g,i)) (on : g.eval e s = some true) (bound : m.boundary i)
    (early : q.late = false) (seen : q.first = false) :
    q.stage ≠ .due ∧ Reached p states s {q with late := true} := by
  obtain ⟨h,a,pc,hb,retag,ins,ne,more⟩ := check.enabled reach line on bound
  exact ⟨(inspect_on ins ne).1 bound,retag _ (more _ (by simp [options,ne,early,seen,bound]))⟩

theorem Closed.dealloc {x n} (check : Closed m d p inp role states) (reach : Reached p states s q)
    (code : e.code = d.body) (hw : inp.window = e.window)
    (line : d.body[s.pc]? = some (g,.dealloc x n)) :
    q.first = false ∧ role ≠ m.sender ∧
      ∀ y : State, y.pc = s.pc+1 → y.fault = false → y.regs = s.regs →
      ∀ rs, Later e y rs → ∀ r ∈ rs, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩ := by
  obtain ⟨v,hs⟩ := check.ready.site (s := s) (e := {e with code := d.body}) line
  have active : v.active := Bool.eq_true_of_not_eq_false fun off =>
    Bool.false_ne_true ((inactive_line check line hs off).1.symm.trans (by simp [boundary]))
  obtain ⟨h,a,pc,hb,_,ins,_⟩ := check.here reach line hs active
  simp only [inspect,ite_true,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.guard_eq_some',
    Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at ins
  obtain ⟨_,⟨⟨first,diff⟩,pass⟩,_⟩ := ins
  refine ⟨first,diff,?_⟩
  intro y atY live regs rs post
  simp only [finish,Option.any_eq_true,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    check.ready.codeEq,← code,List.size_toArray,pc,← atY] at pass
  obtain ⟨path,walks,last,onlyExit⟩ := pass
  apply exit_only hw (fun _ => rfl) (fun _ => rfl) (hb.change regs) live walks last _ post
  exact fun k c mem => beq_iff_eq.mp (onlyExit _ mem)

end Lachesis.Flow.Barriers.Mailbox.Monitor
