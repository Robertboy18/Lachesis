import Proofs.Kit.Barriers.Walk.Delivery
import Proofs.FA4Clc.Steer.Sequence
import Proofs.FA4Clc.Steer.Opening

/-! # Following an actual stream through every guard of the decoded program -/

namespace Lachesis.FA4Clc.Proof

open Exec.Protocol Prog Flow Flow.Barriers Flow.Barriers.Walk Front Mailbox

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat} {p : Program}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {stop : Fin ℓ.nctas × Fin ℓ.nthreads → Nat}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {win : Nat → Nat → Fin 32}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}

def bound (ℓ : KLaunch) (d : KDecoded) :=
  ((ℓ.nctas+2)*(2^24+1)+1)*((d.body.length+1)*(d.body.length+1))+1

theorem Work.Edge.cut {w : Work ℓ} {a b} (h : w.Edge a b) :
    ∃ q t k i, a = w.atCut q t k i := by
  cases h <;> exact ⟨_,_,_,_,rfl⟩

theorem inputsAt (w : Work ℓ) (q : Part) (t k i : Nat) (b : Work.Stop)
    {n x y} (found : (refinement.change (w.atCut q t k i).key b.key).inputs.pair n = some (x,y)) :
    let z := w.stream.payload ((w.atCut q t k i).index + n - 1)
    x.eval (w.atCut q t k i).valuation = bits z 0 64 ∧
      y.eval (w.atCut q t k i).valuation = bits z 64 64 := by
  change (if b.key.1.tail && n == 1 then some (Term.var 4,Term.var 5) else none) = some _ at found
  split at found
  · rename_i act
    have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp act).2
    subst n
    cases found
    exact ⟨rfl,rfl⟩
  contradiction

theorem Prepared.lane {v : Stream} (ok : Prepared d g p) (block : ℓ.block = (512,1,1))
    (h : Blocks description d ℓ "__dynamic_shmem__0" .exit)
    (ha : ℓ.Admits d) (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) (adm : G.Admitted)
    (loads : LoadedPrefix G tape stop) (le : stop t ≤ (runs t).length)
    (el : Warp.Elections ℓ d runs (fun t => t.2.val%32 == (win t.1 (t.2.val/32)).val))
    (R : Responses G tape (fun t => (description.crew.memberAt (ℓ := ℓ) win t).inp) (.mb 2336) index)
    (hist : History G index t.1 v) :
    let w := Work.ofStream (ℓ := ℓ) t.1 v
    let l := description.crew.memberAt (ℓ := ℓ) win t
    Transcript (tape t) l.inp 0 (untilLive (tape t) (stop t)) (l.operands g .boot w.cuts) ∧
      stop t ≤ bound ℓ d := by
  intro w l
  obtain ⟨ha',hi⟩ := h.bounds t
  have mem : l ∈ description.crew.lanes := Crew.member _ ha' hi _
  have check := ok.check l mem
  change refinement.check (refinement.go p g l) 1024 root (entry (32*(t.2.val/32)+t.2.val%32)) at check
  rw [Nat.div_add_mod] at check
  obtain ⟨_,_,window,_,_,first,last⟩ := h.entry win t
  have valid := w.travels.1
  have data : (w.entering 0 0 :: w.route).IsChain
      (refinement.Answers p l (tape t) (untilLive (tape t) (stop t))) := by
    refine valid.1.imp ?_
    intro a b edge
    obtain ⟨q,j,k,i,rfl⟩ := edge.cut
    exact Walk.answers h ha ok.slots ok.names ok.clean ok.pairs hr hx adm loads le
      (reply ok.sync h.aligned hr.2.1 el (h.entry win t).1 (h.addressed win t).rank) R hist
      (fun n => if n < 4 then xyz (pos ℓ.grid t.1) n else w.value j i n)
      rfl rfl (inputsAt w q j k i b)
  have fin : l.last (refinement.project (w.route.getLastD (w.entering 0 0))) := by
    rw [valid.2]
    exact last
  obtain ⟨seen,sz⟩ := Refinement.across (r := refinement) (as := w.route) (g := g)
    (x := tape t) (a := w.entering 0 0)
    ok.code ok.ok window (untilLive.live (tape t) le) (ok.start block t _ rfl) rfl first check
    (valid.1.imp (fun _ _ e => e.legal)) data fin
  refine ⟨seen,?_⟩
  have step : stop t ≤ untilLive (tape t) (stop t) + 1 := by unfold untilLive; split <;> omega
  apply le_trans step
  have len : w.route.length ≤ (ℓ.nctas+2)*(2^24+1)+1 :=
    w.travels.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.succ_le_succ hist.1)) _)
  exact Nat.add_le_add_right (sz.trans (Nat.mul_le_mul_right _ len)) 1

#print axioms Prepared.lane
end Lachesis.FA4Clc.Proof
