import Tests.PairRoom.Source
import Proofs.Exist.Theorem
import Proofs.Kit.FaultReach

/-!
# The four threads of the paired allocation test

The only choices affecting a thread's next state are the meeting
checks. All four warps have one lane, lane zero. By Met that lane
sees its own offer and no other. We can therefore compute the states
once with arbitrary reads and use them for every run of the program.
-/

namespace Lachesis.PairRoom.Sample

variable {test : Sample}

open Front

variable {t : Fin 4} {i : Nat} {l : Line} {runs : Fin 4 → List (StepOut Loc)}

private theorem own_offer (hr : test.core.Runs runs) {k j m o ins}
    (at_ : ownAt runs t i k j = some (.meet m o ins)) {p : Offer → Bool} (good : p o = true) :
    ins.all p = true := by
  have lanes : ∀ u : Fin 4, (test.core.env u).lane = 0 := by cases test <;> native_decide
  have here : ins 0 = some o := (hr.2.1 _ _ _ _ _ _ _ at_ 0 o).2
    ⟨t,i,k,j,ins,at_,lanes t⟩
  apply List.all_eq_true.mpr
  intro q _
  cases h : ins q with
  | none => rfl
  | some x =>
    obtain ⟨u,_,_,_,_,_,eq⟩ := (hr.2.1 _ _ _ _ _ _ _ at_ q x).1 h
    obtain rfl := (lanes u).symm.trans eq
    cases Option.some.inj (h.symm.trans here)
    exact good

theorem accepted (hr : test.core.Runs runs) {r : StepOut Loc} {s z : TState Reg}
    (at_ : (runs t)[i]? = some r) (hv : Valid (test.core.env t) s r z)
    (line : (test.core.env t).code[s.pc]? = some (none,l.instr)) : z.fault = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨g,a,x,ins,hc,_,⟨k,j,hm⟩,_,bad⟩ := Warp.step_fault hv hf
  cases Option.some.inj (hc.symm.trans line)
  have offer : ownAt runs t i k j = some (.meet ((test.core.env t).meet s.meets) ⟨s.pc,x⟩ ins) := by
    simp [ownAt,at_,hm]
  have site : MeetOk s ins := own_offer hr offer (by simp)
  have arg : ArgOk x ins := own_offer hr offer (by simp)
  cases l <;> simp [Warp.Failed,site,arg,Line.instr,Warp.needsLane] at bad

private def attempt : (l : Line) → Choice l.instr
  | .arrive => ((fun _ => none,.arrived 0,.arrived 1),.arrived 0)
  | .wait => ((fun _ => none,.arrived 0,.arrived 1),.arrived 4)
  | .alloc _ => ((fun _ => none,.arrived 0,.arrived 1),.tmem TmemState.init,0,.unheld,
                 .arrived 1,.arrived 2,.tmem TmemState.init,false)
  | .free _ => ((fun _ => none,.arrived 0,.arrived 1),.tmem fullState,.unheld,.tmem fullState,false)
  | .exit => ()

private def takeStep (test : Sample) (t : Fin 4) (s : TState Reg) (l : Line) : TState Reg :=
  ((step (test.core.env t) s none l.instr (attempt l)).map Prod.snd).getD s

/-- State before test a line, computed with a fixed choice of reads. -/
def before (test : Sample) (t : Fin 4) (i : Nat) :=
  ((test.script t).take i).foldl (takeStep test t) (test.core.env t).start

private def succeeds (test : Sample) (t : Fin 4) (i : Nat) : Bool :=
  let env := test.core.env t
  let s := before test t i
  if let some l := (test.script t)[i]? then
    s.pc == env.entry + i && s.clu == (if t.val % 2 = 0 then min i 2 + min (i-4) 2 + min (i-7) 2 else min i 4 + min (i-5) 2) &&
      (step env s none l.instr (attempt l)).any fun out => !out.2.fault
  else true

private theorem steps (test : Sample) : ∀ t : Fin 4, (test.script t).length ≤ 10 ∧
    (∀ i : Fin 10, succeeds test t i.val = true) ∧
    (before test t (test.script t).length).pc = (test.core.env t).code.length := by cases test <;> native_decide

theorem at_line (h : (test.script t)[i]? = some l) :
    (before test t i).pc = (test.core.env t).entry + i ∧
    (before test t i).clu = (if t.val % 2 = 0 then min i 2 + min (i-4) 2 + min (i-7) 2 else min i 4 + min (i-5) 2) ∧
    ∃ r, step (test.core.env t) (before test t i) none l.instr (attempt l) = some (r,before test t (i+1)) ∧
      (before test t (i+1)).fault = false := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have ok := (steps test t).2.1 ⟨i,lt.trans_le (steps test t).1⟩
  simp only [succeeds,h,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨pc,round⟩,ok⟩ := ok
  refine ⟨pc,round,?_⟩
  change (step (test.core.env t) (before test t i) none l.instr (attempt l)).any _ = _ at ok
  cases hs : step (test.core.env t) (before test t i) none l.instr (attempt l) with
  | none => simp [hs] at ok
  | some out =>
    have eq : before test t (i+1) = out.2 := by
      change (((test.script t).take (i+1)).foldl (takeStep test t) (test.core.env t).start) = _
      rw [List.take_add_one,h,List.foldl_append]
      change takeStep test t (before test t i) l = _
      rw [takeStep,hs]; rfl
    exact ⟨out.1,by rw [eq],by rw [eq]; simpa [hs] using ok⟩

private theorem advance {env : Env Reg Loc} {s z : TState Reg} {r : StepOut Loc}
    (clear : s.fault = false) (hf : z.fault = false) {c : Choice l.instr}
    (h : step env s none l.instr c = some (r,z)) :
    z = match (generalizing := false) l with
    | .exit => {s with pc := env.code.length}
    | .arrive | .wait => {s with clu := s.clu+1, meets := s.meets+1}.adv
    | _ => {s with meets := s.meets+1}.adv := by
  rw [step_unguarded clear] at h
  cases l with
  | exit => cases c; exact (Prod.mk.inj (Option.some.inj h)).2.symm
  | arrive | wait =>
    obtain ⟨_,_⟩ := c
    simp only [Line.instr,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,h⟩ := h
    rcases meetStep_cases h with ⟨_,_,next⟩ | ⟨_,_,rfl⟩
    · exact next
    · cases hf
  | alloc =>
    obtain ⟨_,_,_,_,_,_,_,_⟩ := c
    simp only [Line.instr,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := h
    obtain ⟨_,_,ok⟩ := tcStep_cases h
    rcases ok with ⟨_,_,next⟩ | ⟨_,_,rfl⟩
    · exact next
    · cases hf
  | free =>
    obtain ⟨_,_,_,_,_⟩ := c
    simp only [Line.instr,Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
    obtain ⟨_,_,ok⟩ := tcStep_cases h
    rcases ok with ⟨_,_,next⟩ | ⟨_,_,rfl⟩
    · exact next
    · cases hf

theorem path (hr : test.core.Runs runs) (x : Flow.Tape (test.core.env t) (runs t))
    (hi : i ≤ (runs t).length) :
    i ≤ (test.script t).length ∧ x.st i = before test t i := by
  induction i with
  | zero => exact ⟨Nat.zero_le _,x.start⟩
  | succ i ih =>
    have lt : i < (runs t).length := hi
    have at_ := List.getElem?_eq_getElem lt
    have hv := x.step at_
    have ⟨bound,eq⟩ := ih lt.le
    have hl : i < (test.script t).length := by
      apply lt_of_le_of_ne bound
      intro e
      have pc : (x.st i).pc = (test.core.env t).code.length := by rw [eq,e,(steps test t).2.2]
      rw [Valid,pc,List.getElem?_eq_none (Nat.le_refl _)] at hv
      exact hv
    obtain ⟨l,line⟩ : ∃ l, (test.script t)[i]? = some l := ⟨_,List.getElem?_eq_getElem hl⟩
    have code := code_at test t line
    rw [← (at_line line).1,← eq] at code
    have hf := accepted hr at_ hv code
    unfold Valid at hv
    rw [code] at hv
    obtain ⟨c,h⟩ := hv
    have clear := x.fault_free lt
    rw [eq] at h clear
    obtain ⟨r,hs,hn⟩ := (at_line line).2.2
    refine ⟨hl,?_⟩
    exact (advance (l := l) clear hf h).trans (advance (l := l) clear hn hs).symm

theorem prefix_pc (hr : test.core.Runs runs) (x : Flow.Tape (test.core.env t) (runs t))
    (hi : i < (runs t).length) :
    i < (test.script t).length ∧ (x.st i).pc = (test.core.env t).entry + i := by
  have lt : i < (test.script t).length := (path hr x hi).1
  rw [(path hr x hi.le).2]
  exact ⟨lt,(at_line (List.getElem?_eq_getElem lt)).1⟩

theorem bounded (hr : test.core.Runs runs) (t : Fin 4) :
    (runs t).length ≤ 10 := by
  obtain ⟨_,run⟩ := hr.1 t
  obtain ⟨x,_⟩ := Flow.of_run run
  exact (path hr x le_rfl).1.trans (steps test t).1

theorem remaining (hr : test.core.Runs runs) {s : TState Reg}
    (run : Run (test.core.env t) (test.core.env t).start (runs t) s) :
    Exited (test.core.env t) s ↔ (runs t).length = (test.script t).length := by
  obtain ⟨x,rfl⟩ := Flow.of_run run
  rw [(path hr x le_rfl).2]
  have le := (path hr x le_rfl).1
  constructor
  · intro exited
    apply le.antisymm
    by_contra! h
    have line := List.getElem?_eq_getElem h
    rw [Exited,(at_line line).1,code_at test t line] at exited
    cases exited
  · intro h; rw [h,Exited,(steps test t).2.2]; simp

/-- Every warp has one lane, so a meeting holds its own offer alone: `Met` of records holds of their prefixes. -/
private theorem met_prefix {issued : Fin 4 → List (StepOut Loc)} (hm : test.core.Met issued)
    (pre : ∀ t, ∃ tail, issued t = runs t ++ tail) : test.core.Met runs := by
  have lanes : ∀ u : Fin 4, (test.core.env u).lane = 0 := by cases test <;> native_decide
  have own {t i k j x} (h : ownAt runs t i k j = some x) : ownAt issued t i k j = some x := by
    obtain ⟨_,e⟩ := pre t
    cases hr : (runs t)[i]? with
    | none => simp [ownAt,hr] at h
    | some r =>
      simp only [ownAt,hr,Option.bind_some] at h
      simp [ownAt,e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).1,hr,h]
  intro t i k j l x ins at_ q o
  constructor
  · intro h
    obtain ⟨u,_,_,_,_,_,eq⟩ := (hm _ _ _ _ _ _ _ (own at_) q o).1 h
    obtain rfl := (lanes u).symm.trans eq
    have here : ins 0 = some x := (hm _ _ _ _ _ _ _ (own at_) 0 x).2 ⟨t,i,k,j,ins,own at_,lanes t⟩
    cases Option.some.inj (h.symm.trans here)
    exact ⟨t,i,k,j,ins,at_,lanes t⟩
  · rintro ⟨u,_,_,_,_,hy,hu⟩
    exact (hm _ _ _ _ _ _ _ (own at_) q o).2 ⟨u,_,_,_,_,own hy,hu⟩

theorem defined (test : Sample) : ¬test.core.Undefined := by
  rintro ⟨runs,⟨t,s,run,open_,stuck⟩,issued,hb,hm,hs,-⟩
  have pre (u) : ∃ tail, issued u = runs u ++ tail := let ⟨_,tail,_,e,_⟩ := hb u; ⟨tail,e⟩
  have take : (fun u => (issued u).take (runs u).length) = runs := by
    funext u; obtain ⟨_,e⟩ := pre u; simp [e]
  have hr : test.core.Runs runs :=
    ⟨fun u => let ⟨s,_,r,_⟩ := hb u; ⟨s,r⟩,met_prefix hm pre,take ▸ Prog.scheduled_take hs _⟩
  have dif := (remaining hr run).not.mp open_
  obtain ⟨x,rfl⟩ := Flow.of_run run
  have lt := lt_of_le_of_ne (path hr x le_rfl).1 dif
  have line := List.getElem?_eq_getElem lt
  obtain ⟨pc,_,r,hs,_⟩ := at_line line
  apply stuck r (before test t ((runs t).length+1))
  rw [(path hr x le_rfl).2,Valid,pc,code_at test t line]
  exact ⟨_,hs⟩

#print axioms defined

end Lachesis.PairRoom.Sample
