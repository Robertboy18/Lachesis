import Proofs.Kit.Sym

/-!
# Progress to exit in code with only forward branches

`Obstructed` is `Prog.Undefined` with "no valid step" widened to "no local path to exit" (`CanExit`: some choices for
every later instruction, ignoring memory and the other threads), so a program not obstructed is not undefined
(`Undefined.obstructed`). Where every branch goes forward (`Forward`, using the symbolic step's frame lemma for
straight-line instructions, including folded polling), a thread with no local exit has a finite local extension to an
instruction with no valid step (`Forward.failure`); that extension need not have a memory execution.
-/

namespace Lachesis.Prog

set_option linter.unusedSectionVars false

variable {L R : Type} [DecidableEq R] {e : Env R L} {s u : TState R} {r : StepOut L}

private def ahead (pc : Nat) : Instr R → Bool
  | .bra t => pc < t
  | .trap | .exit => true
  | i => (Sym.writes i).isSome

def Forward (e : Env R L) : Bool :=
  e.code.zipIdx.all fun ((_,i),pc) => ahead pc i

theorem Forward.step (h : Forward e) (v : Valid e s r u) :
    s.pc < e.code.length ∧ s.fault = false ∧ (u.fault = true ∨ s.pc < u.pc) := by
  unfold Valid at v
  cases hc : e.code[s.pc]? with
  | none => rw [hc] at v; exact v.elim
  | some p =>
    obtain ⟨g,i⟩ := p
    rw [hc] at v
    have lt := (List.getElem?_eq_some_iff.mp hc).1
    refine ⟨lt,?_,?_⟩
    · obtain ⟨_,v⟩ := v
      cases hf : s.fault with
      | false => rfl
      | true => simp [Lachesis.step,hf] at v
    rcases post_of_step v with ⟨_,c,hs⟩|⟨_,_,rfl⟩
    · have ha : ahead s.pc i := List.all_eq_true.mp h ((g,i),s.pc) (List.mk_mem_zipIdx_iff_getElem?.mpr hc)
      unfold ahead at ha
      split at ha
      · cases c
        cases hs
        exact .inr (of_decide_eq_true ha)
      · cases c
        cases hs
      · cases c
        cases hs
        exact .inr lt
      · obtain ⟨ds,hw⟩ := Option.isSome_iff_exists.mp ha
        exact (Sym.step_frame hw hs).imp_right fun hh => by rw [hh.1]; omega
    exact .inr (Nat.lt_succ_self _)

/-- Earlier records cannot outnumber the program counters passed. -/
theorem Forward.length (h : Forward e) {rs} (run : Run e s rs u) (ok : u.fault = false) :
    s.fault = false ∧ s.pc + rs.length ≤ u.pc := by
  induction rs generalizing s with
  | nil =>
    have eq : u = s := run
    subst u
    exact ⟨ok,le_rfl⟩
  | cons r rs ih =>
    obtain ⟨v,hv,run⟩ := run
    obtain ⟨_,sf,higher⟩ := Forward.step h hv
    obtain ⟨vf,lt⟩ := ih run
    have := higher.resolve_left (by simp [vf])
    exact ⟨sf, by rw [List.length_cons]; omega⟩

/-- A run attaining the bound reaches every intermediate line. -/
theorem Forward.visits (h : Forward e) {rs} (run : Run e s rs u) (ok : u.fault = false)
    (tight : s.pc + rs.length = u.pc) {pc} (lo : s.pc ≤ pc) (hi : pc ≤ u.pc) :
    ∃ xs v, Run e s xs v ∧ v.pc = pc ∧ v.fault = false := by
  induction rs generalizing s with
  | nil =>
    have eq : u = s := run
    subst u
    exact ⟨[],s,rfl,by omega,ok⟩
  | cons r rs ih =>
    obtain ⟨v,hv,run⟩ := run
    obtain ⟨_,sf,higher⟩ := Forward.step h hv
    obtain ⟨vf,lt⟩ := Forward.length h run ok
    have := higher.resolve_left (by simp [vf])
    rw [List.length_cons] at tight
    rcases lo.eq_or_lt with eq|low
    · exact ⟨[],s,rfl,eq,sf⟩
    obtain ⟨xs,w,hw,eq,good⟩ := ih run (by omega) (by omega)
    exact ⟨r :: xs,w,⟨v,hv,hw⟩,eq,good⟩

variable {Th Cta Clu : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] (P : Prog Th Cta Clu L R)

/-- The thread can reach exit from this state given *some* choices for every later instruction, ignoring memory and
the other threads. -/
def CanExit (t : Th) (s : TState R) : Prop :=
  ∃ xs z, Run (P.env t) s xs z ∧ Exited (P.env t) z

/-- `Undefined` with each failure widened to a state from which the thread cannot exit locally. -/
def Obstructed : Prop :=
  ∃ pre : Th → List (StepOut L),
    (∃ t s, Run (P.env t) (P.env t).start (pre t) s ∧ ¬P.CanExit t s) ∧
    ∃ issued,
    (∀ t, ∃ s tail, Run (P.env t) (P.env t).start (pre t) s ∧ issued t = pre t ++ tail ∧
      (tail = [] ∨ ¬P.CanExit t s ∧ ∃ z, RunBy (fun a r b => Valid (P.env t) a r b ∨
        ¬P.CanExit t a ∧ r = ⟨[],[]⟩ ∧ Past (P.env t) a b) s tail z)) ∧
    P.Met issued ∧ P.Scheduled issued ∧
      ∃ (E : Type) (G : Exec (ids Th Cta Clu L) E), P.Executes issued G ∧ G.Admitted

variable {P} {t : Th}

theorem canExit_iff :
    P.CanExit t s ↔ Exited (P.env t) s ∨ ∃ r u, Valid (P.env t) s r u ∧ P.CanExit t u := by
  constructor
  · rintro ⟨_|⟨r,rs⟩,z,h,ex⟩
    · have eq : z = s := h
      exact .inl (eq ▸ ex)
    obtain ⟨u,hv,run⟩ := h
    exact .inr ⟨r,u,hv,rs,z,run,ex⟩
  · rintro (he | ⟨r,u,hv,rs,z,run,ex⟩)
    · exact ⟨[],s,rfl,he⟩
    exact ⟨r :: rs,z,⟨u,hv,run⟩,ex⟩

theorem NoStep.not_canExit (no : NoStep (P.env t) s) : ¬P.CanExit t s := by
  rw [canExit_iff]
  rintro (ex|⟨r,u,hv,_⟩)
  · exact no.1 ex
  exact no.2 r u hv

/-- A thread with no valid step cannot exit locally. -/
theorem Undefined.obstructed (h : P.Undefined) : P.Obstructed := by
  obtain ⟨p,⟨t,s,run,no⟩,rs,hb,he⟩ := h
  refine ⟨p,⟨t,s,run,no.not_canExit⟩,rs,fun u => ?_,he⟩
  obtain ⟨a,xs,hr,eq,more⟩ := hb u
  refine ⟨a,xs,hr,eq,more.imp_right ?_⟩
  rintro ⟨stuck,z,hz⟩
  refine ⟨stuck.not_canExit,z,?_⟩
  clear hr eq stuck more
  induction xs generalizing a with
  | nil => exact hz
  | cons r rs ih =>
    obtain ⟨y,hy,g⟩ := hz
    exact ⟨y,hy.imp_right fun bad => ⟨bad.1.not_canExit,bad.2⟩,ih y g⟩

/-- If all paths are finite, absence of an exit gives a finite witness of local failure. -/
theorem Forward.failure (h : Forward (P.env t)) (no : ¬P.CanExit t s) :
    ∃ xs z, Run (P.env t) s xs z ∧ NoStep (P.env t) z := by
  let rank (a : TState R) := if a.fault then 0 else (P.env t).code.length - a.pc
  induction s using WellFounded.induction (measure rank).wf with
  | h s ih =>
    by_cases hv : ∃ r u, Valid (P.env t) s r u
    · obtain ⟨r,u,v⟩ := hv
      obtain ⟨lt,ok,higher⟩ := Forward.step h v
      have dec : rank u < rank s := by
        simp [rank,ok]
        rcases higher with bad|higher
        · simp [bad,lt]
        split <;> omega
      obtain ⟨xs,z,run,stop⟩ := ih u dec fun exit => no (canExit_iff.mpr (.inr ⟨r,u,v,exit⟩))
      exact ⟨r :: xs,z,⟨u,v,run⟩,stop⟩
    exact ⟨[],s,rfl,fun ex => no ⟨[],s,rfl,ex⟩,fun r u v => hv ⟨r,u,v⟩⟩

/-- A local invariant ruling out failure is enough. It need not mention later effects. -/
theorem Forward.exit (h : Forward (P.env t))
    (safe : ∀ xs z, Run (P.env t) (P.env t).start xs z → ¬NoStep (P.env t) z)
    {ys} (run : Run (P.env t) (P.env t).start ys s) : P.CanExit t s := by
  by_contra no
  obtain ⟨xs,z,more,stop⟩ := Forward.failure h no
  exact safe _ z (run.append more) stop

#print axioms Undefined.obstructed
#print axioms Forward.exit

end Lachesis.Prog
