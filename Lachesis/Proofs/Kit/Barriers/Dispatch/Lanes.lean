import Proofs.Kit.Barriers.Dispatch.Positions
import Proofs.Kit.Barriers.Dispatch.Ledger

/-! # From ordinary tapes to the ledger of all issued instructions

The ordinary monitor run gives the locations of possible failures.
After excluding a failure before the first response, extend it over the
remaining issued records of each lane. -/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Exec.Protocol Front Prog Walk

variable {m : Monitor} {ℓ : KLaunch} {d : KDecoded} {v : String} {base : Nat}
  {runs issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
  {x : Tape ((ℓ.prog d).env t) rs}
  {win : Nat → Nat → Fin 32} {won : Bool} {w : Nat} {unused : LocalWord}

/-- A lane's static certificate, its physical interpretation and its
ordinary trace. The extension uses the same certificate. -/
structure Traced (m : Monitor) (v : String) (base : Nat) (won : Bool)
    {ℓ : KLaunch} {d : KDecoded} {t : Fin ℓ.nctas × Fin ℓ.nthreads} {rs : List (StepOut Loc)}
    (x : Tape ((ℓ.prog d).env t) rs) where
  prog : Program
  inp : Inputs
  states : Graph
  cursor : Nat → Cursor
  act : Nat → Signal
  check : Closed m d prog inp (t.2.val/32) states
  loc : Located m ℓ d t v base
  window : inp.window = ((ℓ.prog d).env t).window
  winner : inp.elected = won
  early : Early m prog states (t.2.val/32) inp.elected x cursor act

theorem traced {Q : Type} [DecidableEq Q] {s : Description Q} {g : Schedule Q LocalWord Nat}
    {finish : Q} {fuel n} {array : Var}
    (audit : m.audit s.crew fuel s.control d n) (ready : s.Evidence d g)
    (block : Blocks s d ℓ v finish) (hr : (ℓ.prog d).Runs runs)
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (low : (s.crew.memberAt (ℓ := ℓ) win t).inp.base ≤ m.band.first) (small : m.lanes < 2^32)
    (holds : Footprints.Holds array d ℓ)
    (full : Footprints.fits array m.full 8) (empty : Footprints.fits array m.empty 8)
    (box : Footprints.fits array m.box 16) (count : (mbCount (m.lanes % 2^32)).isSome) :
    Nonempty (Traced m v (s.crew.memberAt (ℓ := ℓ) win t).inp.base
      (t.2.val%32 == (win t.1 (t.2.val/32)).val) (tape t)) := by
  let chosen := t.2.val%32 == (win t.1 (t.2.val/32)).val
  obtain ⟨p,inp,states,check,hw,he,pass⟩ :=
    certified audit (block.bounds t).1 chosen (block.bounds t).2
  obtain ⟨el',_,window,single,⟨pc,hb⟩,_⟩ := block.entry win t
  have atStart : Reached p states ((ℓ.prog d).env t).start {} := by
    apply at_head hb
    rw [pc]
    exact pass
  have address := block.addressed win t
  have located := locate block.unpaired single address (fun mem => ready.supports mem)
    low small holds full empty box count
  have hw' := hw.symm.trans window
  have he' := he.symm.trans el'
  obtain ⟨qs,act,early⟩ := check.early (tape := tape) located hw' block.aligned hr.2.1
    el he' address.rank atStart
  exact ⟨⟨p,inp,states,qs,act,check,located,hw',he',early⟩⟩

theorem Traced.retire (T : Traced m v base won x) {inp : Inputs}
    (diff : m.full ≠ m.empty) (full : m.full = inp.base + w) (src : inp.source = requestSources (.mb w) unused)
    {i} (hi : i ≤ rs.length) {g a n} (line : d.body[(x.st i).pc]? = some (g,.dealloc a n)) :
    0 < acquires x inp (.mb w) i ∧ t.2.val/32 ≠ m.sender ∧
      ∀ y : State, y.pc = (x.st i).pc+1 → y.fault = false → y.regs = (x.st i).regs →
        ∀ tail, Later ((ℓ.prog d).env t) y tail → ∀ r ∈ tail, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩ := by
  obtain ⟨seen,role,retire⟩ := T.check.dealloc (T.early.place i hi).1 rfl T.window line
  refine ⟨?_,role,retire⟩
  rw [← count_eq (x := x) T.early.step diff full src hi]
  exact Nat.pos_of_ne_zero fun eq => Bool.false_ne_true (seen.symm.trans ((T.early.turns.first hi).2 eq))


variable {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs}
  (paths : ∀ t, Traced m v base (t.2.val%32 == (win t.1 (t.2.val/32)).val) (tape t))
  (full : ∀ t, m.full = (input t).base + w)
  (src : ∀ t, (input t).source = requestSources (.mb w) unused)
include full src

/-- No vector load is possible before the first full wait. -/
theorem acquired {box : Mailbox} (diff : m.full ≠ m.empty)
    (scan : box.Scanned (input t).base (tape t)) (word : box.full = w)
    (T : Traced m v base won (tape t)) {i l h a} (lt : i < (runs t).length)
    (line : d.body[((tape t).st i).pc]? = some (none,.ld .weak (.sp .shared) 8 [l,h] a)) :
    0 < observations tape input w t i := by
  subst w
  obtain ⟨k,rfl,wait⟩ := wait_before (x := tape t) T.early.step diff (full t) scan lt line
  unfold observations
  rw [← count_eq (x := tape t) T.early.step diff (full t) (src t) lt.le,Turns.count_wait wait]
  exact Nat.succ_pos _

include paths in
theorem ledger (low : base ≤ m.band.first)
    (separate : m.full ≠ m.empty ∧ m.full+8 ≤ m.box ∧ m.empty+8 ≤ m.box)
    (aligned : (m.full-base)%8 = 0 ∧ (m.empty-base)%8 = 0) (width : m.lanes = ℓ.nthreads)
    (tail : ∀ t, ∃ ys, issued t = runs t ++ ys ∧
      Later ((ℓ.prog d).env t) ((tape t).st (runs t).length) ys)
    (seen : ∀ t, runs t ≠ issued t → 0 < observations tape input w t (runs t).length)
    (cut : ∀ t, runs t ≠ issued t → ∃ g i, d.body[((tape t).st (runs t).length).pc]? = some (g,i) ∧
      g.eval ((ℓ.prog d).env t) ((tape t).st (runs t).length) = some true ∧ m.boundary i) :
    ∃ L : Ledger m ℓ v base issued,
      (∀ t, ∀ {i r}, (runs t)[i]? = some r → Label m ((ℓ.prog d).env t)
        ((tape t).st i) r ((tape t).st (i+1)) (L.cursor t i) (L.act t i)) ∧
      (∀ t, runs t ≠ issued t → (L.cursor t (runs t).length).stage ≠ .due) ∧
      (∀ t i, i < (runs t).length → (L.cursor t i).late = false) := by
  choose ys eq later using tail
  have seen' (t) (ne : runs t ≠ issued t) : ((paths t).cursor (runs t).length).first = false := by
    have pos := seen t ne
    unfold observations at pos
    rw [← count_eq (x := tape t) (paths t).early.step separate.1 (full t) (src t) le_rfl] at pos
    exact Bool.eq_false_of_not_eq_true fun yes => pos.ne' (((paths t).early.turns.first le_rfl).mp yes)
  choose qs act turns same clear spec using fun t =>
    (paths t).early.extend (paths t).check (paths t).loc (paths t).window
      (eq t) (later t) (fun ne => ⟨seen' t ne,cut t ne⟩)
  let won := fun t : Fin ℓ.nctas × Fin ℓ.nthreads => t.2.val%32 == (win t.1 (t.2.val/32)).val
  have one : ∀ {t u}, t.1 = u.1 → t.2.val/32 = u.2.val/32 → won t → won u → t = u := by
    intro t u cta warp a b
    simp only [won,beq_iff_eq,cta,warp] at a b
    exact Prod.ext cta (Fin.ext (by omega))
  have tm (t) : Turns m (t.2.val/32) (won t) (issued t).length (qs t) (act t) := by
    rw [show won t = (paths t).inp.elected from (paths t).winner.symm]
    exact turns t
  refine ⟨⟨qs,act,won,one,tm,fun {t} => spec t,low,separate,aligned,width⟩,?_,clear,?_⟩
  · intro t i r hit
    obtain ⟨q,a⟩ := same t i (List.getElem?_eq_some_iff.mp hit).1
    change Label _ _ _ _ _ (qs t i) (act t i)
    rw [q,a]
    exact (paths t).early.step hit
  intro t i hi
  change (qs t i).late = false
  rw [(same t i hi).1]
  exact ((paths t).early.place i hi.le).2.1

theorem unique {L : Ledger m ℓ v base issued} {M}
    (steps : ∀ t, ∀ {i r}, (runs t)[i]? = some r → Label m ((ℓ.prog d).env t)
      ((tape t).st i) r ((tape t).st (i+1)) (L.cursor t i) (L.act t i))
    (early : ∀ t i, i < (runs t).length → (L.cursor t i).late = false)
    (safe : ∀ t, t.2.val/32 = m.sender → runs t ≠ issued t →
      M ≤ observations tape input w t (runs t).length) : L.UniqueThrough M := by
  intro t i role hi before
  apply early
  by_contra! le
  have ne : runs t ≠ issued t := fun same => by rw [same] at le; omega
  have after := safe t role ne
  unfold observations at after
  rw [← count_eq (x := tape t) (steps t) L.separate.1 (full t) (src t) le_rfl] at after
  exact before.not_ge (after.trans (Turns.count_mono _ le))

end Lachesis.Flow.Barriers.Mailbox.Monitor
