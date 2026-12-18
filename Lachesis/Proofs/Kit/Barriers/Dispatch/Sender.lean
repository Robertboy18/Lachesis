import Proofs.Kit.Barriers.Dispatch.Lanes
import Proofs.Kit.Barriers.Dispatch.Delivery
import Proofs.Kit.Barriers.Visits.Limit

/-! # Close the sender's response history

First use the empty history. No lane can have loaded a response, so
a failure must already have passed its first full wait. If some sender
can fail, use one with the fewest full waits. All sends needed to
justify its prefix are then unique. The same argument rules it out.
-/

namespace Lachesis.Flow.Barriers.Mailbox.Monitor

open Exec.Protocol Front Prog Walk

variable {m : Monitor} {ℓ : KLaunch} {d : KDecoded} {v : String} {base : Nat}
  {Q E : Type} {s : Description Q} {finish : Q} {box : Mailbox}
  {win : Nat → Nat → Fin 32} {unused : LocalWord}
  {input : Fin ℓ.nctas × Fin ℓ.nthreads → Inputs}
  {runs issued : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}

theorem replies (block : Blocks s d ℓ v finish) (offset : m.box-base = box.offset)
    (full : ∀ t, m.full = (input t).base + box.full)
    (src : ∀ t, (input t).source = requestSources (.mb box.full) unused)
    (baseEq : ∀ t, (s.crew.memberAt (ℓ := ℓ) win t).inp.base = (input t).base)
    (low : base ≤ m.band.first)
    (separate : m.full ≠ m.empty ∧ m.full+8 ≤ m.box ∧ m.empty+8 ≤ m.box)
    (aligned : (m.full-base)%8 = 0 ∧ (m.empty-base)%8 = 0) (width : m.lanes = ℓ.nthreads)
    (paths : ∀ t, Traced m v base (t.2.val%32 == (win t.1 (t.2.val/32)).val) (tape t))
    (scan : ∀ t, box.Scanned (input t).base (tape t))
    (he : (ℓ.prog d).Executes issued G) (hs : (ℓ.prog d).Scheduled issued) (adm : G.Admitted)
    (tail : ∀ t, ∃ ys, issued t = runs t ++ ys ∧
      Later ((ℓ.prog d).env t) ((tape t).st (runs t).length) ys)
    (cut : ∀ t, runs t ≠ issued t → ∃ g i, d.body[((tape t).st (runs t).length).pc]? = some (g,i) ∧
      g.eval ((ℓ.prog d).env t) ((tape t).st (runs t).length) = some true ∧ m.boundary i)
    (exclude : ∀ M (pay : Fin ℓ.nctas → Nat → Nat),
      (∀ j n, (pay j n).testBit clcSuccess → Inside ℓ.grid (position (pay j n))) →
      (∀ {t i}, i < (runs t).length → observations tape input box.full t i ≤ M →
        ReplyAt (tape t) (input t) (.mb box.full) (pay t.1) i) →
      ∀ t, runs t ≠ issued t → observations tape input box.full t (runs t).length ≤ M →
        0 < M ∧ t.2.val/32 ≠ m.sender) :
    ∃ pay : Fin ℓ.nctas → Nat → Nat,
      (∀ j n, (pay j n).testBit clcSuccess → Inside ℓ.grid (position (pay j n))) ∧
      ∀ {t i}, i < (runs t).length →
        ReplyAt (tape t) (input t) (.mb box.full) (pay t.1) i := by
  classical
  let age := fun t => observations tape input box.full t (runs t).length
  have seen (t) (ne : runs t ≠ issued t) : 0 < age t := by
    by_contra! le
    have bad := exclude 0 (fun _ _ => 0) (by simp) (by
      intro u i lt bound l h a line
      exact ((acquired full src separate.1 (scan u) rfl (paths u) lt line).not_ge bound).elim) t ne le
    exact Nat.lt_irrefl 0 bad.1
  obtain ⟨L,steps,clear,early⟩ := ledger paths full src low separate aligned width tail seen cut
  have sub (t) : runs t <+: issued t := by
    obtain ⟨ys,eq,_⟩ := tail t
    exact ⟨ys,eq.symm⟩
  have give := fun {M} (safe : ∀ t : Fin ℓ.nctas × Fin ℓ.nthreads,
      t.2.val/32 = m.sender → runs t ≠ issued t → M ≤ age t) =>
    L.responses block block.positive offset full src baseEq scan steps clear sub he hs adm
      (unique full src steps early safe)
  have complete (t : Fin ℓ.nctas × Fin ℓ.nthreads) (role : t.2.val/32 = m.sender) :
      runs t = issued t := by
    by_contra ne
    have some : ∃ n, ∃ u : Fin ℓ.nctas × Fin ℓ.nthreads,
        u.2.val/32 = m.sender ∧ runs u ≠ issued u ∧ age u = n := ⟨_,t,role,ne,rfl⟩
    obtain ⟨u,role',ne',eq⟩ := Nat.find_spec some
    obtain ⟨pay,inside,read⟩ := give (M := Nat.find some)
      (fun v r h => Nat.find_min' some ⟨v,r,h,rfl⟩)
    exact (exclude _ pay inside read u ne' eq.le).2 role'
  obtain ⟨pay,inside,read⟩ := give (M := Finset.univ.sup age)
    (fun v r h => (h (complete v r)).elim)
  exact ⟨pay,inside,fun {t _} lt => read lt
    ((observations_mono tape input box.full t lt.le).trans (Finset.le_sup (f := age) (Finset.mem_univ t)))⟩

#print axioms replies
end Lachesis.Flow.Barriers.Mailbox.Monitor
