import Proofs.Kit.Realizable.Exhaust
import Proofs.Kit.Realizable.Front.LayoutFacts

/-!
# Realizability from a maximal cut

At a cut maximizing the sum of the run lengths, even a silent step
would increase that sum. Every live line therefore waits or meets.
Returning a group, exposing a fault, and exhibiting a joint hang each
contradict maximality or safety.

The proof starts with `Prefix` and `Cut` in Base. Admission proves that
the same rank works on the whole prefix and on the events before a
joint stop. Stops turns that restriction into a hang. WaveEnd gives the
common extension argument for whole and stopped records, using the
last-write scan in History and the decoded geometry in LayoutFacts.
Ordinary applies it to one independent line. For the remaining lines,
Exhaust combines poll attempts with rendezvous, and Groups schedules
warps by meeting slot and CTA barrier word.
-/

namespace Lachesis.Realizable

open Front Exec List
open Finish (Th)

variable {ℓ : KLaunch} {d : KDecoded}

/-- A decoded kernel of one unpaired CTA a cluster (`KDecoded.cluster`, `KDecoded.paired`), whose launch's lanes of one
warp agree on each CTA barrier's count (`Counts`), whose tensor maps' elements are at most 16 bytes wide (`Elements`),
which is not undefined, whose admitted runs are bounded and which does not hang, has complete runs (`Runs`, its
responses `Scheduled` included) with an admitted execution. -/
theorem realizable {text : String} (hd : decodeKernelText text = .ok d) (h1 : d.cluster = (1, 1, 1)) (hp : d.paired = false)
    (hc : Counts ℓ d) (hm : Elements ℓ)
    (hu : ¬(ℓ.prog d).Undefined)
    (hn : ∃ n, ∀ runs, (ℓ.prog d).Runs runs → ∀ (E : Type) (G : Exec (ids (Th ℓ) Nat Nat Loc) E),
      (ℓ.prog d).Executes runs G → G.Admitted → ∀ t, (runs t).length ≤ n)
    (hh : ¬(ℓ.prog d).Hangs) :
    ∃ runs, (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Runs runs ∧
      ∃ (E : Type) (X : Exec (ids (Th ℓ) Nat Nat Loc) E), (ℓ.prog d).Executes runs X ∧ X.Admitted := by
  obtain ⟨n,hn⟩ := hn
  have bound (a : Cut ℓ d) : ∀ t, (a.rs t).length ≤ n := by
    obtain ⟨hr,E,G,hx,ha⟩ := a.sound a.ok
    exact hn _ hr E G hx ha
  obtain ⟨a,largest⟩ := longest (fun a : Cut ℓ d => a.rs) (initial ℓ d) ⟨n,bound⟩
  refine ⟨a.rs,fun t => ⟨_,a.run t,.inl ?_⟩,a.sound a.ok⟩
  by_contra live
  obtain ⟨hr,_,_,hx,ha⟩ := a.sound a.ok
  have geo := Layout.facts hd hm h1 hp
  have no : ¬Grows a := by
    rintro ⟨b,hb,u,lt⟩
    exact (not_lt_of_ge (largest b))
      (Finset.sum_lt_sum (fun j _ => (hb j).length_le) ⟨u,Finset.mem_univ _,lt⟩)
  have choices := fun u => enabled hu hr hx ha (a.run u)
  have active : ∀ u g i, ((ℓ.prog d).env u).code[(a.s u).pc]? = some (g,i) →
      g.eval ((ℓ.prog d).env u) (a.s u) = some true ∧ independent i = false := by
    intro u g i line
    obtain ⟨r,z,hv⟩ := choices u (by unfold Exited; rw [line]; simp)
    have notOrd : ¬(g.eval ((ℓ.prog d).env u) (a.s u) = some false ∨ independent i) := by
      exact fun h => no (ordinary geo a line h hv)
    unfold Valid at hv
    rw [line] at hv
    rcases post_of_step hv with ⟨on_,_⟩ | ⟨off,_⟩
    · exact ⟨on_,Bool.eq_false_iff.mpr fun h => notOrd (.inr h)⟩
    · exact (notOrd (.inl off)).elim
  rcases waiting hd geo hc a no choices active ⟨t,live⟩ with
    ⟨p,ok,u,live',fault⟩ | ⟨p,stop,ok,stopped,each⟩
  · obtain ⟨hr,_,_,hx,ha⟩ := p.sound ok
    obtain ⟨r,s,hv⟩ := enabled hu hr hx ha (p.run u) live'
    unfold Valid at hv
    split at hv
    · obtain ⟨_,h⟩ := hv
      simp [step,fault] at h
    · exact hv
  · exact hh (p.at_stops stop ok stopped each)

/-- A safe one-dimensional launch (`KLaunch.line`) of a checked kernel whose CTA barriers name literal counts is
realizable: the shape every toy kernel's claim uses. -/
theorem of_safe {text : String} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat}
    {allocs : List Alloc} (hs : ((KLaunch.line G B D args allocs).prog d).Safe)
    {code sr ps} (hb : checkText text code sr ps = true)
    (hi : code.all fun p => match p.2 with | .bar _ x _ => (x matches .imm _) | _ => true) :
    let ℓ := KLaunch.line G B D args allocs
    ∃ runs, (ℓ.prog d).Complete runs ∧ (ℓ.prog d).Runs runs ∧
      ∃ (E : Type) (X : Exec (ids (Th ℓ) Nat Nat Loc) E), (ℓ.prog d).Executes runs X ∧ X.Admitted := by
  obtain ⟨hu,⟨n,hn⟩,hh⟩ := hs
  have hI := KDecoded.is_of hb hd
  refine realizable hd hI.cluster hI.paired (counts_of_immediate ?_) (by simp [Elements,KLaunch.line])
    hu ⟨n,fun rs hr E X hx ha => (hn rs hr E X hx ha).1⟩ hh
  rwa [hI.body]

#print axioms longest
#print axioms initial
#print axioms waiting
#print axioms realizable
#print axioms of_safe

end Lachesis.Realizable
