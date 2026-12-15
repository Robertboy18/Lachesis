import Proofs.Kit.Barriers.Program.Watch
import Proofs.Kit.Barriers.Trace.Blocks

/-! # A live shuffle takes the offer of another reached instruction -/

namespace Lachesis.Flow.Barriers.Watch

open Front

variable {d : KDecoded} {ℓ : KLaunch}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {g : Guard Nat} {i : Instr Nat}
  {k : Nat} {b : Bank} {inp : Inputs} {table : Table}
  {wins : Fin ℓ.nctas × Fin ℓ.nthreads → Bool}

theorem transfer (met : (ℓ.prog d).Met runs)
    {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
    (elec : Warp.Elections ℓ d runs wins) (winner : inp.elected = wins t)
    (hw : inp.window = ((ℓ.prog d).env t).window)
    (mapped : ∀ {a z}, ((ℓ.prog d).env t).mapa a 0 = some z → z = a)
    (hk : k < (runs t).length) (live : ((tape t).st (k+1)).fault = false)
    (hc : d.body[((tape t).st k).pc]? = some (g,i))
    (hg : g.eval ((ℓ.prog d).env t) ((tape t).st k) = some true)
    (hb : Holds (fun _ => 0) b ((tape t).st k))
    (give : ∀ {u j g dst q a mask x}, j < (runs u).length → u.2.val/32 = t.2.val/32 →
      ((tape u).st j).meets < ((tape t).st (k+1)).meets →
      d.body[((tape u).st j).pc]? = some (g,.shfl .idx dst q a (.imm 0) (.imm 31) mask) →
      g.eval ((ℓ.prog d).env u) ((tape u).st j) = some true →
      ((tape u).st j).val ((ℓ.prog d).env u) a = some x → bits x 0 32 ∈ offers table ((tape u).st j).pc) :
    ∃ c ∈ updates inp table ((tape t).st k).pc b i, Holds (fun _ => 0) c ((tape t).st (k+1)) := by
  have hit := List.getElem?_eq_getElem hk
  have hv := (tape t).step hit
  obtain ⟨_,_,_,hc',facts⟩ := Warp.stepFacts hv
  cases hc.symm.trans hc'
  have take := took hc hg ((tape t).fault_free hk) hv
  by_cases sh : ∃ d q a m, i = .shfl .idx d q a (.imm 0) (.imm 31) m
  · obtain ⟨dst,q,a,mask,rfl⟩ := sh
    obtain ⟨mt,step⟩ := take
    obtain ⟨u,j,x,hj,_,wp,pc,meets,fires,src,regs⟩ := Warp.prologue.supplied met tape hit hc step live
    have less : ((tape u).st j).meets < ((tape t).st (k+1)).meets := by
      rw [← meets,facts.meets live,ite_eq_left ⟨hg,rfl⟩]
      exact Nat.lt_succ_self _
    have mode := give hj wp.symm less (pc ▸ hc : d.body[((tape u).st j).pc]? =
      some (g,.shfl .idx dst q a (.imm 0) (.imm 31) mask)) fires src
    rw [← pc] at mode
    have ne : (offers table ((tape t).st k).pc).isEmpty ≠ true :=
      fun he => List.ne_nil_of_mem mode (List.isEmpty_iff.mp he)
    rw [updates,ite_eq_right ne]
    exact ⟨_,List.mem_map_of_mem mode,((hb.set (fits_term.mpr rfl) dst).set (fits_term.mpr rfl) q).change regs⟩
  have reply := known_reply elec winner mapped hk live hc hg
    (fun eq => (sh ⟨_,_,_,_,eq⟩).elim)
  have eq : updates inp table ((tape t).st k).pc b i = [revise inp b ((tape t).st k).pc i] := by
    unfold updates
    split
    · exact (sh ⟨_,_,_,_,rfl⟩).elim
    rfl
  rw [eq]
  exact ⟨_,List.mem_cons_self,revise_holds hw hb take reply (facts.regs live)⟩

end Lachesis.Flow.Barriers.Watch

/-! ## One table of allowed shuffle offers per role -/

namespace Lachesis.Flow.Barriers.Watch

variable {Q : Type} (w : Watch) (c : Crew Q) (body : List Line) (p : Program) (fuel a : Nat)

def group (table : Table) (win : Bool) : Bool := Id.run do
  let l := c.lane a 0 win
  let lanes := (c.members a).map fun i => c.lane a i win
  let .ok (states,_) := w.gather p l.inp table (lanes.map Lane.start) fuel | return false
  return (lanes.all fun x => x.inp.window == l.inp.window && x.inp.elected == l.inp.elected &&
      states.contains (trim p x.start.pc x.start.resume)) &&
    states.toList.all (w.valid p l.inp table a states)

def role : Bool :=
  let l := c.lane a 0 true
  match w.gather p l.inp ∅ [l.start] fuel with
  | .error _ => false
  | .ok (ss,table) =>
    let x := w.focus p l.start ss
    w.eligible body x && [false,true].all (w.group c x fuel a table)

def sweep (control : Nat → Bool) (n : Nat) :=
  (w.slice control body n).any fun s => (List.range c.roles).all (w.role c body s fuel)

/-- The sampled lane and the fuel have disappeared. All wins share
a single table. Each initial state has an explicit inclusion proof. -/
def Covered := ∀ r < c.roles, ∃ x table, Ready w x body ∧
  ∀ win, ∃ (inp : Inputs), ∃ states, ∀ i < c.size r, let l := c.lane r i win
    l.inp.window = inp.window ∧ l.inp.elected = inp.elected ∧
    w.closed x inp table r l.start states

variable {w c body p fuel a}

private theorem members {table win} (h : w.group c p fuel a table win) :
    ∃ (inp : Inputs), ∃ states, ∀ i < c.size a, let l := c.lane a i win
      l.inp.window = inp.window ∧ l.inp.elected = inp.elected ∧ w.closed p inp table a l.start states := by
  simp only [group,Id.run] at h
  split at h
  case h_1 states _ _ =>
    simp only [pure,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
    refine ⟨(c.lane a 0 win).inp,states,?_⟩
    intro i hi l
    have mem := h.1 l (List.mem_map_of_mem (List.mem_range.mpr hi))
    exact ⟨mem.1.1,mem.1.2,Bool.and_eq_true_iff.mpr ⟨mem.2,List.all_eq_true.mpr h.2⟩⟩
  contradiction

theorem certified {control n} (h : w.sweep c body fuel control n) : w.Covered c body := by
  simp only [sweep,Option.any_eq_true] at h
  obtain ⟨p,hp,ha⟩ := h
  intro r hr
  have pass := List.all_eq_true.mp ha r (List.mem_range.mpr hr)
  simp only [role] at pass
  split at pass
  · contradiction
  rename_i ss table _
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp pass
  refine ⟨_,table,preparation ?_ ok,fun win => members (List.all_eq_true.mp all win (by cases win <;> simp))⟩
  exact code_of (p := p) hp

end Lachesis.Flow.Barriers.Watch

/-!
## A closed set covers every reached operand

Induct on the number of warp meetings, then the record index on one
lane. Consuming a shuffle requires a successful meeting. Its offering
lane is at the same meeting number as the receiver before that step.
All other instructions use just the preceding state of the same lane.
-/

namespace Lachesis.Flow.Barriers.Watch

open Exec.Protocol Front

variable {w : Watch} {Q : Type} [DecidableEq Q] {s : Description Q} {ℓ : KLaunch} {d : KDecoded}
  {v : String} {finish : Q} {sched : Schedule Q LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {k : Nat} {g : Guard Nat} {i : Instr Nat}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}

/-- Inspect just the demanded operands. Even at a faulting step the
input valuation has been justified in the strict live prefix. -/
def Passes (w : Watch) (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)) :=
  ∀ {t k g i}, k < (runs t).length →
    d.body[((tape t).st k).pc]? = some (g,i) →
    g.eval ((ℓ.prog d).env t) ((tape t).st k) = some true →
    (w.request i).isNone = false →
    ∃ args, (w.inputs i).mapM (((tape t).st k).val ((ℓ.prog d).env t)) = some args ∧ w.allow (t.2.val/32) ((tape t).st k).pc (g,i) args

/-- Availability through a live prefix, including an unperformed next instruction. -/
theorem Covered.through (h : w.Covered s.crew d.body) (block : Blocks s d ℓ v finish)
    (ready : s.Evidence d sched) (hr : (ℓ.prog d).Runs runs)
    (hk : k ≤ (runs t).length) (clean : ((tape t).st k).fault = false)
    (hc : d.body[((tape t).st k).pc]? = some (g,i))
    (hg : g.eval ((ℓ.prog d).env t) ((tape t).st k) = some true)
    (ne : (w.request i).isNone = false) :
    ∃ args, (w.inputs i).mapM (((tape t).st k).val ((ℓ.prog d).env t)) = some args ∧
      w.allow (t.2.val/32) ((tape t).st k).pc (g,i) args := by
  let a := t.2.val/32
  obtain ⟨p,table,hp,all⟩ := h a (block.bounds t).1
  choose inp states ok using all
  obtain ⟨win,elec⟩ := Warp.live_winners hr
  let won := fun u : Fin ℓ.nctas × Fin ℓ.nthreads => u.2.val%32 == (win u.1 (u.2.val/32)).val
  have localFacts (u : Fin ℓ.nctas × Fin ℓ.nthreads) (ha : u.2.val/32 = a) :
      let env := (ℓ.prog d).env u
      let start := (s.crew.memberAt (ℓ := ℓ) win u).start
      (inp (won u)).window = env.window ∧ (inp (won u)).elected = won u ∧
        w.closed p (inp (won u)) table a start (states (won u)) := by
    obtain ⟨el,_,window,_⟩ := block.entry win u
    have bounds : u.2.val%32 < s.crew.size a := ha ▸ (block.bounds u).2
    obtain ⟨hw,he,pass⟩ := ok (won u) _ bounds
    change (s.crew.lane (u.2.val/32) (u.2.val%32) (won u)).inp.window = _ at window
    change (s.crew.lane (u.2.val/32) (u.2.val%32) (won u)).inp.elected = won u at el
    rw [ha] at window el
    refine ⟨hw.symm.trans window,he.symm.trans el,?_⟩
    change w.closed p _ _ a (s.crew.lane (u.2.val/32) (u.2.val%32) (won u)).start _
    rw [ha]
    exact pass
  have cover (m : Nat) (u : Fin ℓ.nctas × Fin ℓ.nthreads) (ha : u.2.val/32 = a)
      (j : Nat) (lt : j ≤ (runs u).length) (live : ((tape u).st j).fault = false) (sm : ((tape u).st j).meets < m) :
      Reached p (states (won u)) ((tape u).st j) := by
    induction m generalizing u j with
    | zero => omega
    | succ m ih =>
      obtain ⟨hw,he,check⟩ := localFacts u ha
      induction j with
      | zero =>
        obtain ⟨_,_,_,_,⟨pc,hb⟩,_⟩ := block.entry win u
        rw [(tape u).start]
        refine ⟨_,_,hb,fun _ _ => rfl,?_⟩
        rw [pc]
        exact Std.HashSet.mem_iff_contains.mpr (Bool.and_eq_true_iff.mp check).1
      | succ j step =>
        have prior : j < (runs u).length := lt
        have hv := (tape u).step (List.getElem?_eq_getElem prior)
        obtain ⟨_,_,_,line,facts⟩ := Warp.stepFacts hv
        have early : ((tape u).st j).meets < m+1 := by rw [facts.meets live] at sm; omega
        obtain ⟨z,use⟩ := ready.supports (List.mem_of_getElem? line)
        apply (step prior.le ((tape u).fault_free prior) early).step hp check hv live line use
        intro fires b hb
        apply transfer hr.2.1 elec he hw (block.addressed win u).rank prior live line fires hb
        intro y r g' dst q a' mask x last wp smaller pc fire arg
        obtain ⟨window,_,checked⟩ := localFacts y (wp.trans ha)
        exact (ih y (wp.trans ha) r last.le ((tape y).fault_free last) (by omega)).offer hp window checked pc fire arg
  obtain ⟨window,_,checked⟩ := localFacts t rfl
  obtain ⟨args,eq,allow,_⟩ := (cover _ t rfl k hk clean (Nat.lt_succ_self _)).operands hp window checked hc hg ne
  exact ⟨_,eq,allow⟩

theorem Covered.passes (h : w.Covered s.crew d.body) (block : Blocks s d ℓ v finish)
    (ready : s.Evidence d sched) (hr : (ℓ.prog d).Runs runs) : w.Passes tape := by
  intro t k g i hk
  exact h.through block ready hr hk.le ((tape t).fault_free hk)

theorem Covered.atEnd {z : State} (h : w.Covered s.crew d.body) (block : Blocks s d ℓ v finish)
    (ready : s.Evidence d sched) (hr : (ℓ.prog d).Runs runs)
    (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) z)
    (clean : z.fault = false) (hc : d.body[z.pc]? = some (g,i))
    (hg : g.eval ((ℓ.prog d).env t) z = some true) (ne : (w.request i).isNone = false) :
    ∃ args, (w.inputs i).mapM (z.val ((ℓ.prog d).env t)) = some args ∧
      w.allow (t.2.val/32) z.pc (g,i) args := by
  classical
  choose traces _ using fun u => of_run (hr.1 u).choose_spec
  obtain ⟨x,rfl⟩ := of_run run
  let T := Function.update traces t x
  have eq : T t = x := Function.update_self ..
  have got := h.through (tape := T) (t := t) (k := (runs t).length) (g := g) (i := i)
    block ready hr le_rfl
  rw [eq] at got
  exact got clean hc hg ne

end Lachesis.Flow.Barriers.Watch
