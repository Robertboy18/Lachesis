import Proofs.FA4.Flow.Lse
import Proofs.FA4.Allocator.Agreement
import Proofs.FA4.Warp.Can
import Proofs.FA4.Stats.Projection
import Proofs.FA4.Protocol.Projection
import Proofs.FA4.Matrix.Cases

/-!
# The first instruction missing from a run

For the length bound any tape suffices. For progress take the particular final state the caller supplied. Only the allocation address has to come from memory, and only when the next instruction is the deallocation. Its record is already in this run, so all tapes see the same address.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {f : Profile ℓ runs} {i pc : Nat} {r : StepOut Loc}
  {x : ThreadTape d runs t} {b : List Row} {s : Slice} {l : Log} {c : Call} {table : Census}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

private theorem available (hi : Inputs ℓ d runs f.wins)
    (zero : ∀ {g a n k}, d.body[(x.st i).pc]? = some (g,.dealloc a n) → Allocator.Base runs t k → k = 0)
    (hb : Route (inspectAll table) (f.wins t) x b) (hr : b[i]? = some ⟨s,pc,some c⟩)
    (hl : x.Live i) (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hcheck : allocCheck (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) l)
    (hm : (pc,some c) ∈ l) (hp : resource pc)
    (hseen : Seen ((ℓ.prog d).env t) (x.st i) (some (c.eval (s.word ℓ (loadedBase x) t.1)))) :
    ∃ r v, Valid ((ℓ.prog d).env t) (x.st i) r v := by
  obtain ⟨hw,he,hc⟩ := alloc_case hs hcheck hm hp
  have h := allocator_effects hi.decode hi.contract (t := t) hl.2
  obtain rfl := Option.some.inj hc
  simp only [resource,Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with ((rfl | rfl) | rfl) | rfl
  · exact (h.1 hseen).1
  · exact ((scalar_effects hi.decode hi.contract (t := t) hl.2).1 280 (by decide) (by decide) hseen).1
  · exact (h.2.1 hseen).1
  · apply (h.2.2 (loadedBase x) hseen).1
    obtain ⟨z,ds,⟨g,hcode,_⟩,args,data,hp,_⟩ := hseen
    obtain ⟨a,n,rfl⟩ := (dealloc_port hp).2
    exact zero hcode (hb.address hi allocation hw hr hl he)

private theorem nextStep (h : Book (inspectAll table) d f)
    (zero : ∀ {g a n k}, d.body[(x.st (runs t).length).pc]? = some (g,.dealloc a n) →
      Allocator.Base runs t k → k = 0)
    (hb : Route (inspectAll table) (f.wins t) x b) (hr : b[(runs t).length]? = some ⟨s,pc,some c⟩)
    (hl : x.Live (runs t).length) :
    ∃ r v, Valid ((ℓ.prog d).env t) (x.st (runs t).length) r v := by
  have hm := List.mem_of_getElem? hr
  obtain ⟨ha,hs,_⟩ := hb.bounds _ hm
  obtain ⟨l,hcheck,hmem⟩ := hb.complete s hs ha
  have hh := hcheck.labels
  have hc := h.input.contract
  have hd := h.input.decode
  have hp := (hmem _ _).mp hm
  obtain ⟨hpc,hseen⟩ := hb.seen hr hl
  change Seen _ _ (some (c.eval (s.word ℓ (loadedBase x) t.1))) at hseen
  rcases dispatch_cases (hh.total hp) with ht | ht | ht | ht | ht | ht | ht
  · exact (Protocol.protocol hd hc hs hh.protocol hp hl.2 hseen ht).1
  · exact (Matrix.cases hd hc hs hh.matrix hp hpc hl.2 hseen ht).1
  · exact Meetings.can hd hc hseen ht hl.2 x.last_run h.input.elect
  · exact (Stats.step hd hc hs hh.stats hp hl.2 hseen ht).1
  · exact available h.input zero hb hr hl hs hh.alloc hp ht hseen
  · exact (simple_steps hd hc hl.2 hseen (simple_ok ht _)).1
  · exact (lse_step hd hc hcheck hp hl.2 hseen ht).1

theorem Book.next (h : Book (inspectAll table) d f) (cert : Checked (inspectAll table) d)
    (hl : x.Live (runs t).length) (he : ¬Exited ((ℓ.prog d).env t) (x.st (runs t).length))
    (zero : ∀ {g a n k}, d.body[(x.st (runs t).length).pc]? = some (g,.dealloc a n) →
      Allocator.Base runs t k → k = 0) :
    ∃ r v, Valid ((ℓ.prog d).env t) (x.st (runs t).length) r v := by
  obtain ⟨b,hb⟩ := Suffix.route cert h.input x
  have : ∃ z, b[(runs t).length]? = some z := ⟨_,List.getElem?_eq_getElem (hb.endpoint hl he)⟩
  obtain ⟨⟨s,pc,c⟩,hr⟩ := this
  cases c with
  | none => exact (hb.seen hr hl).2.1
  | some c => exact nextStep h zero hb hr hl

/-- The deallocation leaves only a silent path to exit, even when it fails. -/
theorem Book.retire (h : Book (inspectAll table) d f) (cert : Checked (inspectAll table) d)
    (hl : x.Live i) {g a n} (hc : d.body[(x.st i).pc]? = some (g,.dealloc a n)) :
    ∀ u : State, u.pc = (x.st i).pc+1 → u.fault = false → u.regs = (x.st i).regs →
      ∀ tail, Prog.Later ((ℓ.prog d).env t) u tail → ∀ r ∈ tail, r = ⟨[],[]⟩ ∨ r = ⟨[[.exit]],[]⟩ := by
  obtain ⟨b,hb⟩ := Suffix.route cert h.input x
  have lt : i < b.length := by
    rcases hl.1.eq_or_lt with rfl | lt
    · exact hb.endpoint hl (fun he => Option.some_ne_none _ (hc.symm.trans he))
    exact lt.trans_le hb.length
  obtain ⟨⟨s,pc,c⟩,hr⟩ : ∃ z, b[i]? = some z := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨hp,_,retire⟩ := hb.follows i _ hr (by simpa using hl)
  simp only [Nat.zero_add] at hp retire
  change (x.st i).pc = pc at hp
  have eq := hp.symm.trans (Allocator.Context.free_pc h.input.decode hc)
  cases eq
  have hm := List.mem_of_getElem? hr
  obtain ⟨ha,hs,_⟩ := hb.bounds _ hm
  obtain ⟨l,hcheck,hmem⟩ := hb.complete s hs ha
  obtain ⟨_,_,rfl⟩ := alloc_case hs hcheck.labels.alloc ((hmem _ _).mp hm) (by decide)
  rw [hp]
  exact retire rfl

theorem Book.thread (h : Book (inspectAll table) d f) (cert : Checked (inspectAll table) d)
    (H : Allocator.Context d f G) (t : Thread ℓ) :
    (runs t).length ≤ d.body.length * (tiles ℓ + 1) * (2^24 + 1) ∧
    ∀ v, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) v →
      Exited ((ℓ.prog d).env t) v ∨ ∃ r v', Valid ((ℓ.prog d).env t) v r v' := by
  constructor
  · obtain ⟨x,b,hp⟩ := h.pages t
    exact hp.route.length.trans (hp.route.size h.input.contract)
  intro v hv
  obtain ⟨x,rfl⟩ := of_run hv
  apply or_iff_not_imp_left.mpr
  intro he
  have hi := h.input
  have hl : x.Live (runs t).length :=
    ⟨le_rfl,H.no_fault h.points hi.decode hi.contract hi.run hv⟩
  exact h.next cert hl he (fun _ hb => H.zero hb)

end Lachesis.FA4.Cut
