import Proofs.Kit.Barriers.Visits.First
import Proofs.Kit.Barriers.Walk.Delivery

/-!
# Count a particular mailbox's turns at an arbitrary register state

Only a parity loop can add to this count. Its guard and both operands
are compared by the ordinary register agreement. No PC hint, matching
of load sites to waits or closed formula for the phase is required.
-/

namespace Lachesis.Flow.Barriers

open Exec.Protocol

variable {L : Type} {e f : Env Nat L} {s t : State} {inp inp' : Inputs}
  {g : Guard Nat} {z : Instr Nat} {ps : List Pulse} {w : LocalWord} {b : Option Bool}

namespace Mailbox

def bump (e : Env Nat Front.Loc) (inp : Inputs) (w : LocalWord) (s : State) :=
  ((signals ((observe e inp s).getD [])).filter (waitsOn w)).length

variable {e f : Env Nat Front.Loc} {n : Nat} {C : Warp.Cert}

theorem bump.nonzero (line : e.code[s.pc]? = some (g,z)) (h : bump e inp (.mb n) s ≠ 0) :
    ∃ d a q hint, z = .waitLoop .acquire .cta d a .parity q [] d false hint := by
  cases obs : observe e inp s with
  | none => simp [bump,obs,signals] at h
  | some xs =>
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _
      (show (signals xs).filter (waitsOn (.mb n)) ≠ [] from
        fun eq => h (by simp [bump,obs,eq]))
    obtain ⟨hp,hw⟩ := List.mem_filter.mp hp
    have mem := (List.mem_filter.mp hp).1
    cases p <;> simp [waitsOn] at hw
    subst hw
    rcases waiting_line (signal_of_observe obs mem line).2 mem with ⟨d,a,q,hint,eq,_⟩|⟨_,_,_,_,bad⟩
    · exact ⟨d,a,q,hint,eq⟩
    contradiction

theorem bump.same (line : e.code[s.pc]? = some (g,z)) (line' : f.code[t.pc]? = some (g,z))
    (checked : consistent C s.pc (g,z)) (bits : Warp.RAgree C s t)
    (window : f.window = e.window) (base : inp.base = inp'.base) (src : inp.source = inp'.source) :
    bump e inp (.mb n) s = bump f inp' (.mb n) t := by
  by_cases h : ∃ d a q hint, z = .waitLoop .acquire .cta d a .parity q [] d false hint
  swap
  · have l : bump e inp (.mb n) s = 0 := Classical.byContradiction fun ne => h (nonzero line ne)
    have r : bump f inp' (.mb n) t = 0 := Classical.byContradiction fun ne => h (nonzero line' ne)
    rw [l,r]
  obtain ⟨d,a,q,hint,rfl⟩ := h
  simp only [consistent,Bool.and_eq_true] at checked
  obtain ⟨⟨⟨_,guard⟩,addr⟩,phase⟩ := checked
  have eq : observe e inp s = observe f inp' t := by
    simp only [observe,line,line',Warp.guard_eq (env := e) (env' := f) bits guard,uses,port,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def,ite_true,Uses.checked,Uses.observe,onAddress,List.mapM_cons,List.mapM_nil,base,src,
      Warp.val_eq window bits addr,Warp.val_eq window bits phase]
  rw [bump,bump,eq]

end Mailbox

end Lachesis.Flow.Barriers

/-!
## Convergence on a proved stream of vector replies

The change to the input of the mask *search* is dispensable. The
accepted certificate checks the decoded body and uses only the
actual values of complete reads through the stop.
-/

namespace Lachesis.Flow.Barriers.Mailbox

open Exec.Protocol Front Walk

def replyLoad : Flow.Line → Bool
  | (none,.ld .weak (.sp .shared) 8 [_,_] _) => true
  | _ => false

/-- Use the existing search to propose narrow masks at the results. -/
def hint : Flow.Line → Flow.Line
  | (none,.ld .weak (.sp .shared) 8 [l,h] _) =>
    (none,.ld .weak (.sp .param) 8 [l,h] (.imm 0))
  | z => z

def masks (d : KDecoded) :=
  let code := d.body.map hint
  Warp.infer true true code d.sregs (Warp.nregsOf code)

def maskCheck (d : KDecoded) (C : Warp.Cert) :=
  C.covers replyLoad d && d.body.zipIdx.all fun (z,p) => consistent C p z

theorem acquires_succ {e : Env Nat Loc} {rs : List (StepOut Loc)} (x : Tape e rs)
    (inp : Inputs) (w : LocalWord) (i : Nat) :
    acquires x inp w (i+1) = acquires x inp w i + bump e inp w (x.st i) := by
  simp only [acquires,contacts,Nat.sub_zero,List.range'_1_concat,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.filter_append,List.length_append,Nat.zero_add]
  congr 1
  rw [List.filter_map,List.length_map]
  rfl

private theorem both_set {C : Warp.Cert} {s t : State} (bits : Warp.RAgree C s t) (r v : Nat) :
    Warp.RAgree C (s.set r v) (t.set r v) := by
  intro j
  by_cases hj : j = r
  · simp only [TState.set,hj,ite_true]
    cases C.M r <;> simp [Warp.Agree]
  simpa [TState.set,hj] using bits j

variable {E : Type} {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}
  {w : Nat} {C : Warp.Cert} {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {v : Fin ℓ.nctas → Stream}

def observations (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs) (w : Nat)
    (t : Fin ℓ.nctas × Fin ℓ.nthreads) :=
  acquires (tape t) (input t) (.mb w)

theorem Responses.agree (R : Responses G tape input (.mb w) index)
    (history : ∀ j, History G index j (v j)) (loads : LoadedPrefix G tape stop)
    (le : ∀ t, stop t ≤ (runs t).length)
    {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j} {z : Flow.Line} (cta : t.1 = u.1)
    (hi : i < stop t) (hj : j < stop u)
    (same : ((tape t).st i).pc = ((tape u).st j).pc)
    (line : d.body[((tape t).st i).pc]? = some z)
    (line' : d.body[((tape u).st j).pc]? = some z)
    (state : Warp.Joint C tape (observations tape input w) t u i j) (vec : replyLoad z) :
    Warp.WSync C d.body.length ((tape t).st (i+1)) ((tape u).st (j+1)) := by
  unfold replyLoad at vec
  split at vec
  swap
  · contradiction
  have lt := hi.trans_le (le t)
  have lu := hj.trans_le (le u)
  have a := R.vector (history t.1) lt line (loads hi line)
  have b := R.vector (history u.1) lu line' (loads hj line')
  obtain ⟨⟨meeting,bits,_⟩,_,age⟩ := state
  unfold observations at age
  dsimp only at a b
  rw [turn_eq _ _ lt,age,cta] at a
  rw [turn_eq _ _ lu] at b
  rw [a,b]
  refine ⟨meeting,both_set (both_set bits _ _) _ _,?_⟩
  change ∃ p, C.inRegion _ p (((tape t).st i).pc+1) ∧ C.inRegion _ p (((tape u).st j).pc+1)
  rw [same]
  generalize ((tape u).st j).pc+1 = q
  exact ⟨if C.cv q then q else C.J q,by by_cases h : C.cv q <;> simp [Warp.Cert.inRegion,h],
    by by_cases h : C.cv q <;> simp [Warp.Cert.inRegion,h]⟩

theorem Responses.common (R : Responses G tape input (.mb w) index)
    (history : ∀ j, History G index j (v j)) (loads : LoadedPrefix G tape stop)
    (le : ∀ t, stop t ≤ (runs t).length)
    (base : ∀ t u, (input t).base = (input u).base)
    (src : ∀ t u, (input t).source = (input u).source)
    (check : maskCheck d C) (single : d.paired = false) (block : Warp.Blk ℓ) (ha : ℓ.Admits d)
    (names : (d.V.vars.map (·.name)).Nodup) (clean : d.body.all (fun gi => !Warp.writesParam gi.2))
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) (adm : G.Admitted) :
    Warp.Common C tape stop := by
  obtain ⟨rules,conv⟩ := Bool.and_eq_true_iff.mp check
  have atLine {p z} (line : d.body[p]? = some z) : consistent C p z :=
    List.all_eq_true.mp conv _ (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  apply Warp.Evidence.common (special := replyLoad) (count := observations tape input w) _ hr.2.1 block
  refine ⟨rules,le,fun t => rfl,?_,?_,?_⟩
  · intro t i r lt atI
    exact Warp.param_step single ha names clean hr hx adm atI ((tape t).step atI)
      (fun _ _ _ _ _ atL j _ _ _ ev => loads lt atL j _ ev)
  · intro t i lt off
    obtain ⟨_,g,z,line,_⟩ := Warp.stepFacts ((tape t).step (List.getElem?_eq_getElem (lt.trans_le (le t))))
    rw [observations,acquires_succ]
    apply Nat.add_eq_left.mpr
    by_contra nz
    obtain ⟨_,_,_,_,rfl⟩ := bump.nonzero line nz
    have good := atLine line
    simp [consistent,off] at good
  intro t u i j z cta warp hi hj same line line' state
  refine ⟨?_,R.agree history loads le cta hi hj same line line' state⟩
  obtain ⟨g,z⟩ := z
  have window := (Warp.mates (ℓ := ℓ) (d := d) (t := t) (t' := u) (congrArg Fin.val cta) warp).window
  have eq := state.equal
  unfold observations at eq ⊢
  rw [acquires_succ,acquires_succ,eq,bump.same line line' (atLine line) state.regs.2.1 window (base _ _) (src _ _)]

end Lachesis.Flow.Barriers.Mailbox
