import Mathlib.Order.Prod.Lex.Basic
import Proofs.Kit.Warp.Sites
import Proofs.Kit.Warp.Blocks
import Proofs.Kit.Barriers.Wait.Minimal

/-!
# Positions at convergent visits

Between such visits a lane can be on either side of a branch. Count a
visit upon *leaving* the line. For a strict order on every record,
put intermediate steps before that visit, ordered by local index.
Neither the number of iterations nor the number of visits in a loop
body has to be known in advance.
-/

namespace Lachesis.Warp

open Flow

namespace Cert

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)}
  (C : Cert) (x : Tape e rs) {i j m : Nat}

def visits : Nat → Nat
  | 0 => 0
  | i+1 => visits i + (C.cv (x.st i).pc).toNat

theorem visits_mono : Monotone (C.visits x) :=
  monotone_nat_of_le_succ fun i => by rw [visits]; omega

theorem prior (h : m < C.visits x i) :
    ∃ j, j < i ∧ C.visits x j = m ∧ C.cv (x.st j).pc := by
  induction i with
  | zero => simp [visits] at h
  | succ i ih =>
    by_cases p : m < C.visits x i
    · obtain ⟨j,lt,same,cv⟩ := ih p
      exact ⟨j,Nat.lt_succ_of_lt lt,same,cv⟩
    rw [visits] at h
    cases cv : C.cv (x.st i).pc <;> simp [cv] at h
    · omega
    exact ⟨i,by omega,by omega,cv⟩

theorem earlier (conv : C.cv (x.st i).pc) (lt : i < j) :
    C.visits x i < C.visits x j := by
  have le := C.visits_mono x (show i+1 ≤ j from lt)
  rw [visits,conv] at le
  exact le

def position (i : Nat) : ℕ ×ₗ ℕ :=
  if C.cv (x.st i).pc then toLex (2 * C.visits x i + 1,0)
  else toLex (2 * C.visits x i,i)

theorem monotone : StrictMono (C.position x) := by
  intro i j lt
  have le := C.visits_mono x lt.le
  have small := C.earlier x (i := i) (j := j)
  unfold position
  split_ifs with a b
  · exact Prod.Lex.left _ _ (by have := small a lt; omega)
  · exact Prod.Lex.left _ _ (by have := small a lt; omega)
  · exact Prod.Lex.left _ _ (by omega)
  · rcases le.eq_or_lt with h|h
    · rw [h]
      exact Prod.Lex.right _ lt
    exact Prod.Lex.left _ _ (by omega)

variable {C x} {e' : Env Nat L} {rs' : List (StepOut L)} {y : Tape e' rs'}

theorem corresponding (cv : C.cv (x.st i).pc) (same : C.position y j = C.position x i) :
    C.cv (y.st j).pc ∧ C.visits y j = C.visits x i := by
  by_cases c : C.cv (y.st j).pc <;> simp [position,cv,c] at same ⊢ <;> omega

theorem compare (cv : C.cv (x.st i).pc) (lt : C.position x i < C.position y j) :
    C.visits x i < C.visits y j := by
  unfold position at lt
  rw [ite_eq_left cv] at lt
  split at lt <;> rw [Prod.Lex.toLex_lt_toLex] at lt <;> dsimp only at lt <;> omega

theorem previous (cv : C.cv (x.st i).pc) (lt : C.position x i < C.position y j) :
    ∃ k, k < j ∧ C.position y k = C.position x i := by
  obtain ⟨k,hk,eq,hv⟩ := C.prior y (compare cv lt)
  exact ⟨k,hk,by simp [position,cv,hv,eq]⟩

end Cert

end Lachesis.Warp

/-!
## Reuse the local mask rule where it suffices

A client can justify particular writes by agreement of dynamic inputs.
Those lines must be convergent. In a divergent region the existing
checker still has to accept every instruction, and both lanes must
rejoin before exiting. This last test is needed only for progress.
-/

namespace Lachesis.Warp

open Flow Front

namespace Cert

def fixed (C : Cert) (g : Guard Nat) (i : Instr Nat) : Bool :=
  C.guardU g && (choiceOf i).all C.U

def bounded (n p : Nat) (g : Guard Nat) (i : Instr Nat) :=
  !(i matches .exit) && (succs p g i).all (· < n)

/-- The extra test for equality of exits includes a fall-through
off the end. An exceptional line has to prove the same register
and control-flow postcondition as an ordinary line. -/
def check (C : Cert) (exceptional : Flow.Line → Bool) (n p : Nat) (z : Flow.Line) :=
  (C.line true n p z.1 z.2 || (C.cv p && exceptional z)) &&
  ((C.cv p && C.fixed z.1 z.2) || bounded n p z.1 z.2)

/-- Check the special registers at entry with the existing checker.
The per-instruction checks are all against the original code. -/
def covers (C : Cert) (exceptional : Flow.Line → Bool) (d : KDecoded) :=
  C.ok true true [] d.sregs && d.body.zipIdx.all fun (z,p) =>
    C.check exceptional d.body.length p z

variable {C : Cert} {d : KDecoded} {ℓ : KLaunch} {exceptional : Flow.Line → Bool}
  {p : Nat} {z : Flow.Line}

theorem localCheck (h : C.covers exceptional d) (atP : d.body[p]? = some z) :
    C.check exceptional d.body.length p z :=
  List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 _ (List.mk_mem_zipIdx_iff_getElem?.mpr atP)

theorem opening (h : C.covers exceptional d) (blk : Blk ℓ) {t u : Fin ℓ.nctas × Fin ℓ.nthreads}
    (cta : (t.1 : Nat) = u.1) (warp : (t.2 : Nat)/32 = (u.2 : Nat)/32) :
    WSync C d.body.length ((ℓ.prog d).env t).start ((ℓ.prog d).env u).start := by
  have hc : C.ok true true [] d.sregs := (Bool.and_eq_true_iff.mp h).1
  have a := start_sync (d := { d with body := [] }) (C := C) hc blk cta warp
  have cv := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
  refine ⟨rfl,?_,0,?_,?_⟩
  · exact a.2.1
  all_goals simp [KLaunch.prog,KLaunch.env,threadEnv,Env.start,inRegion,cv]

variable {L : Type} {e f : Env Reg L} {n : Nat} {g : Guard Reg} {i : Instr Reg}
    {s u : TState Reg} {x y : Nat}

theorem stays (b : bounded e.code.length s.pc g i) (v : nextPc e s g i = some x) :
    x < e.code.length := by
  obtain ⟨no,all⟩ := Bool.and_eq_true_iff.mp b
  refine of_decide_eq_true (List.all_eq_true.mp all x ?_)
  unfold nextPc at v
  clear all
  cases g with
  | none =>
    cases i <;> simp_all [Guard.eval,succs,Option.bind_eq_some_iff]
    obtain ⟨u,_,hit⟩ := v
    simp [List.mem_of_getElem? hit]
  | some pb =>
    cases hg : Guard.eval e s (some pb) with
    | none => simp [hg] at v
    | some b =>
      cases b <;> cases i <;> simp_all [succs,Option.bind_eq_some_iff]
      obtain ⟨u,_,hit⟩ := v
      simp [List.mem_of_getElem? hit]

theorem leaves [DecidableEq L] (checked : C.check exceptional e.code.length s.pc (g,i))
    (mates : Mates e f) (eq : s.pc = u.pc) (bits : RAgree C s u)
    (v : nextPc e s g i = some x) (w : nextPc f u g i = some y) :
    x < e.code.length ↔ y < e.code.length := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2 with uniform | bound
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp uniform).2
    have same := nextPc_eq mates bits eq a b
    rw [v,w] at same
    cases same
    rfl
  have b' : bounded f.code.length u.pc g i := by rw [mates.code,←eq]; exact bound
  exact iff_of_true (stays bound v) (by rw [←mates.code]; exact stays b' w)

end Cert

end Lachesis.Warp

/-!
## Alignment through the needed part of any two peer tapes

There is no commitment to what a load past the first pending
instruction could read. The side input can use a count of earlier
uniform observations, proved equal at matching visits.
-/

namespace Lachesis.Warp

open Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j : Nat} {C : Cert}
  {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {count : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Nat}

/-- The clock counts a class of earlier observations such as a
particular word's acquires. Its two laws are step-local. -/
structure Joint (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (count : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Nat)
    (t u : Fin ℓ.nctas × Fin ℓ.nthreads) (i j : Nat) : Prop where
  regs : WSync C d.body.length ((tape t).st i) ((tape u).st j)
  inside : ((tape t).st i).pc < d.body.length ↔ ((tape u).st j).pc < d.body.length
  equal : count t i = count u j

theorem Joint.symm (h : Joint C tape count t u i j) : Joint C tape count u t j i :=
  ⟨h.regs.symm,h.inside.symm,h.equal.symm⟩

structure Common (C : Cert) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat) : Prop where
  bound : ∀ t, stop t ≤ (runs t).length
  states : ∀ {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j},
    t.1 = u.1 → t.2.val/32 = u.2.val/32 →
    i ≤ stop t → j ≤ stop u →
    ((tape t).st i).fault = false → ((tape u).st j).fault = false →
    C.visits (tape t) i = C.visits (tape u) j →
    WSync C d.body.length ((tape t).st i) ((tape u).st j) ∧
      (((tape t).st i).pc < d.body.length ↔ ((tape u).st j).pc < d.body.length)

/-- It is enough to check one step in one lane inside a region
and one step of the two lanes where they are together. -/
theorem compare_tapes
    (bound : ∀ t, stop t ≤ (runs t).length)
    (start : ∀ t u : Fin ℓ.nctas × Fin ℓ.nthreads, t.1 = u.1 → t.2.val/32 = u.2.val/32 →
      Joint C tape count t u 0 0)
    (alone : ∀ {t u i j}, i < stop t → C.cv ((tape t).st i).pc = false →
      ((tape t).st (i+1)).fault = false →
      Joint C tape count t u i j → Joint C tape count t u (i+1) j)
    (both : ∀ {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j}, t.1 = u.1 → t.2.val/32 = u.2.val/32 →
      i < stop t → j < stop u → C.cv ((tape t).st i).pc → C.cv ((tape u).st j).pc →
      ((tape t).st (i+1)).fault = false → ((tape u).st (j+1)).fault = false →
      Joint C tape count t u i j → Joint C tape count t u (i+1) (j+1)) :
    ∀ {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j},
      t.1 = u.1 → t.2.val/32 = u.2.val/32 → i ≤ stop t → j ≤ stop u →
      ((tape t).st i).fault = false → ((tape u).st j).fault = false →
      C.visits (tape t) i = C.visits (tape u) j → Joint C tape count t u i j := by
  intro t u i j cta warp lt lu ft fu same
  induction i generalizing j with
  | zero =>
    induction j with
    | zero => exact start _ _ cta warp
    | succ j ih =>
      have before : C.visits (tape u) j = 0 ∧ C.cv ((tape u).st j).pc = false := by
        rw [Cert.visits,Cert.visits] at same
        cases h : C.cv ((tape u).st j).pc <;> simp [h] at same ⊢
        exact same.symm
      exact (alone lu before.2 fu (ih (Nat.le_of_lt lu) ((tape u).fault_free (lu.trans (bound u)))
        before.1.symm).symm).symm
  | succ i ih =>
    have ti : i < (runs t).length := lt.trans (bound t)
    have live := (tape t).fault_free ti
    rw [Cert.visits] at same
    cases ct : C.cv ((tape t).st i).pc with
    | false =>
      simp [ct] at same
      exact alone lt ct ft (ih (Nat.le_of_lt lt) lu live fu same)
    | true =>
      simp [ct] at same
      induction j with
      | zero => simp [Cert.visits] at same
      | succ j hj =>
        have uj : j < (runs u).length := lu.trans (bound u)
        have other := (tape u).fault_free uj
        rw [Cert.visits] at same
        cases cu : C.cv ((tape u).st j).pc with
        | false =>
          simp [cu] at same
          exact (alone lu cu fu (hj (Nat.le_of_lt lu) other same).symm).symm
        | true =>
          simp [cu] at same
          exact both cta warp lt lu ct cu ft fu (ih (Nat.le_of_lt lt) (Nat.le_of_lt lu) live other same)

theorem has_line (lt : i < (runs t).length) : ((tape t).st i).pc < d.body.length := by
  obtain ⟨_,_,_,eq,_⟩ := stepFacts ((tape t).step (List.getElem?_eq_getElem lt))
  exact (List.getElem?_eq_some_iff.mp eq).1

theorem Common.matched (h : Common C tape stop) (cta : t.1 = u.1) (warp : t.2.val/32 = u.2.val/32)
    (lt : i < stop t) (lu : j < stop u) (cv : C.cv ((tape t).st i).pc)
    (eq : C.position (tape u) j = C.position (tape t) i) :
    ((tape t).st i).pc = ((tape u).st j).pc ∧
    ((tape t).st i).meets = ((tape u).st j).meets ∧ RAgree C ((tape t).st i) ((tape u).st j) := by
  obtain ⟨cv',count⟩ := Cert.corresponding cv eq
  have hi := lt.trans_le (h.bound t)
  have hj := lu.trans_le (h.bound u)
  obtain ⟨⟨meets,bits,m,left,right⟩,_⟩ := h.states cta warp lt.le lu.le
    ((tape t).fault_free hi) ((tape u).fault_free hj) count.symm
  exact ⟨(pc_of_head left cv (has_line hi)).trans (pc_of_head right cv' (has_line hj)).symm,meets,bits⟩

/-- A lane which exits before a peer's convergent position is impossible. -/
theorem Common.exits (h : Common C tape stop) (cta : t.1 = u.1) (warp : t.2.val/32 = u.2.val/32)
    (lt : i < stop t) (cv : C.cv ((tape t).st i).pc)
    (all : stop u = (runs u).length)
    (done : Exited ((ℓ.prog d).env u) ((tape u).st (runs u).length)) :
    ∃ j, j < stop u ∧ C.position (tape u) j = C.position (tape t) i := by
  have full : (runs u).length ≤ stop u := all.ge
  have last := (tape u).until_exit done
  have outside : ¬((tape u).st (runs u).length).pc < d.body.length :=
    not_lt_of_ge (List.getElem?_eq_none_iff.mp done)
  rcases Nat.lt_trichotomy (C.visits (tape t) i) (C.visits (tape u) (runs u).length) with small|same|large
  · obtain ⟨j,hj,eq,y⟩ := C.prior (tape u) small
    exact ⟨_,hj.trans_le full,by simp [Cert.position,eq,cv,y]⟩
  · have hi := lt.trans_le (h.bound t)
    exact (outside ((h.states cta warp lt.le full ((tape t).fault_free hi) last same).2.mp (has_line hi))).elim
  obtain ⟨k,hk,eq,_⟩ := C.prior (tape t) large
  have hi := (hk.trans lt).trans_le (h.bound t)
  exact (outside ((h.states cta warp (hk.trans lt).le full ((tape t).fault_free hi) last eq).2.mp
    (has_line hi))).elim

end Lachesis.Warp

/-!
## Discharge the step conditions by the existing local mask theorem

The dynamic evidence concerns only the additional information
requested from a line. In particular, the client supplies no
alignment assumption at a loop, vote or transfer.
-/

namespace Lachesis.Warp

open Flow Front

variable {ℓ : KLaunch} {d : KDecoded}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j : Nat} {C : Cert}
  {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {count : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Nat}
  {special : Flow.Line → Bool}

structure Evidence (C : Cert) (special : Flow.Line → Bool)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat)
    (count : Fin ℓ.nctas × Fin ℓ.nthreads → Nat → Nat) : Prop where
  check : C.covers special d
  bound : ∀ t, stop t ≤ (runs t).length
  start : ∀ t, count t 0 = 0
  param : ∀ {t i r}, i < stop t → (runs t)[i]? = some r →
    ParamOk (paramVal d ℓ) ((ℓ.prog d).env t) ((tape t).st i) r
  quiet : ∀ {t i}, i < stop t → C.cv ((tape t).st i).pc = false → count t (i+1) = count t i
  update : ∀ {t u : Fin ℓ.nctas × Fin ℓ.nthreads} {i j z},
    t.1 = u.1 → t.2.val/32 = u.2.val/32 → i < stop t → j < stop u →
    ((tape t).st i).pc = ((tape u).st j).pc →
    d.body[((tape t).st i).pc]? = some z → d.body[((tape u).st j).pc]? = some z →
    Joint C tape count t u i j →
    count t (i+1) = count u (j+1) ∧
      (special z → WSync C d.body.length ((tape t).st (i+1)) ((tape u).st (j+1)))

variable (ok : Evidence C special tape stop count)
include ok

theorem Evidence.alone (lt : i < stop t) (off : C.cv ((tape t).st i).pc = false)
    (live : ((tape t).st (i+1)).fault = false)
    (state : Joint C tape count t u i j) :
    Joint C tape count t u (i+1) j := by
  have hi := lt.trans_le (ok.bound t)
  obtain ⟨_,g,x,line,facts⟩ := stepFacts ((tape t).step (List.getElem?_eq_getElem hi))
  have checked := Cert.localCheck ok.check line
  simp [Cert.check,off] at checked
  have inside := has_line (tape := tape) hi
  exact ⟨(region_step checked.1 off inside rfl facts rfl state.regs).2 live,
    iff_of_true (Cert.stays checked.2 (facts.pc live)) (state.inside.mp inside),
    (ok.quiet lt off).trans state.equal⟩

omit ok in
private theorem as_meeting {r : StepOut Loc} {l o ins}
    (atI : (runs t)[i]? = some r) (meet : MeetR r l o ins) : MeetIn (runs t) l o ins := by
  obtain ⟨k,j,h⟩ := meet
  exact meetIn_of_ownAt (i := i) (k := k) (j := j) (by rw [ownAt,atI]; exact h)

theorem Evidence.together (met : (ℓ.prog d).Met runs)
    (cta : t.1 = u.1) (warp : t.2.val/32 = u.2.val/32) (lt : i < stop t) (lu : j < stop u)
    (cv : C.cv ((tape t).st i).pc) (cv' : C.cv ((tape u).st j).pc)
    (ft : ((tape t).st (i+1)).fault = false) (fu : ((tape u).st (j+1)).fault = false)
    (state : Joint C tape count t u i j) : Joint C tape count t u (i+1) (j+1) := by
  have hm := mates (ℓ := ℓ) (d := d) (t := t) (t' := u) (congrArg Fin.val cta) warp
  have hi := lt.trans_le (ok.bound t)
  have hj := lu.trans_le (ok.bound u)
  obtain ⟨meets,bits,p,left,right⟩ := state.regs
  have pc := (pc_of_head left cv (has_line hi)).trans (pc_of_head right cv' (has_line hj)).symm
  have atI := List.getElem?_eq_getElem hi
  have atJ := List.getElem?_eq_getElem hj
  have a := (tape t).step atI
  have b := (tape u).step atJ
  obtain ⟨_,g,x,line,facts⟩ := stepFacts a
  obtain ⟨_,g',x',line',facts'⟩ := stepFacts b
  rw [env_code] at line line'
  obtain ⟨age,extra⟩ := ok.update cta warp lt lu pc line (by rw [← pc]; exact line) state
  rw [← pc,line] at line'
  cases line'
  have checked := Cert.localCheck ok.check line
  refine ⟨?_,Cert.leaves checked hm pc bits (facts.pc ft) (facts'.pc fu),age⟩
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1 with localRule|other
  · exact (conv_step localRule cv hm rfl line rfl pc.symm meets bits a b facts facts'
      (fun _ _ _ _ _ h h' => met_eq met (as_meeting atI h) (as_meeting atJ h'))
      (fun _ _ _ h => met_own met (as_meeting atI h)) (ok.param lt atI) (ok.param lu atJ)).2.1 ft fu
  exact extra (Bool.and_eq_true_iff.mp other).2

/-- Matching visits agree on the number of observations even at a live
endpoint, where the next convergent line need not have stepped. -/
theorem Evidence.joint (met : (ℓ.prog d).Met runs) (blk : Blk ℓ)
    (cta : t.1 = u.1) (warp : t.2.val/32 = u.2.val/32)
    (hi : i ≤ stop t) (hj : j ≤ stop u)
    (ft : ((tape t).st i).fault = false) (fu : ((tape u).st j).fault = false)
    (same : C.visits (tape t) i = C.visits (tape u) j) :
    Joint C tape count t u i j := by
  refine compare_tapes (count := count) ok.bound ?_ (fun i off live a => ok.alone i off live a)
    (fun cta warp i j cv cv' ft fu a => ok.together met cta warp i j cv cv' ft fu a)
    cta warp hi hj ft fu same
  intro t u cta warp
  refine ⟨?_,?_,(ok.start t).trans (ok.start u).symm⟩
  · rw [(tape t).start,(tape u).start]
    exact Cert.opening ok.check blk (congrArg Fin.val cta) warp
  rw [(tape t).start,(tape u).start]
  rfl

theorem Evidence.common (met : (ℓ.prog d).Met runs) (blk : Blk ℓ) :
    Common C tape stop := by
  refine ⟨ok.bound,?_⟩
  intro t u i j cta warp hi hj ft fu same
  have h := ok.joint met blk cta warp hi hj ft fu same
  exact ⟨h.regs,h.inside⟩

end Lachesis.Warp

/-! ## The same convergent visit result with no further sources of uniformity -/

namespace Lachesis.Warp

open Flow Front

theorem Inputs.common {ℓ : KLaunch} {d : KDecoded}
    {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
    {C : Cert} (h : Inputs ℓ d runs) (hr : (ℓ.prog d).Runs runs)
    (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (block : Blk ℓ) (tested : C.covers (fun _ => false) d) :
    Common C tape (fun t => (runs t).length) := by
  apply Evidence.common (special := fun _ => false) (count := fun _ _ => 0) _ hr.2.1 block
  refine ⟨tested,fun _ => le_rfl,fun _ => rfl,?_,fun _ _ => rfl,?_⟩
  · intro t i r lt atI
    exact h atI ((tape t).step atI) ((tape t).prior lt.le)
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  exact ⟨rfl,by simp⟩

end Lachesis.Warp
