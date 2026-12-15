import Proofs.FA4.Output.Normalize.Graph

/-!
# The final sum load identifies a tile

A correction lane has one final sum read per group and tile. Use its
checked statistics projection to recognize that visit, independently
of the data held in the register. This relates a slice of the register
proof to the same visit in the safety profile.
-/

namespace Lachesis.FA4.Out.Log

open Lachesis.Front Lachesis.Flow
open Cut (Slice Page)
open Normalize (start)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i g dst a : Nat} {addr : Src Reg} {s : Slice} {l : Flow.Log}
  {table : Cut.Census} {rows : List Cut.Row} {call : Option Call}

def mark (ℓ : KLaunch) (g a : Nat) : Point := ⟨a+1,keys ℓ,start g⟩

private theorem cell (ht : Matrix.Correction c u) (hg : g < 2) (ha : a < passes ℓ u.1) :
    ∃ b : Stats.Cell ℓ, b.Uses u false ∧ b.point false = mark ℓ g a := by
  let b : Stats.Cell ℓ := ⟨a,keys ℓ,128*g+u.2.val%128,false,(keys_range ℓ).1,le_rfl,
    fun _ => rfl,by omega⟩
  have hu := ht.group
  refine ⟨b,⟨ha,?_⟩,?_⟩
  · simp [b,Stats.Cell.request,Stats.Request.lane]
    omega
  · simp [b,Stats.Cell.point,Stats.Cell.request,Stats.Request.pc,mark,start]
    omega

theorem reached (H : History d f G) (ht : Matrix.Correction c u) (hg : g < 2)
    (ha : a < passes ℓ u.1) : f.reached u (mark ℓ g a) := by
  obtain ⟨b,hb,he⟩ := cell ht hg ha
  rw [← he]
  exact H.reached (H.statistics.prior hb)

theorem listed (ht : Matrix.Correction c u) (hg : g < 2) (ha : a < passes ℓ u.1)
    (h : Slice.Expected (Cut.inspectAll table) ℓ d (loadedBase x) u (f.wins u)
      ⟨a+1,keys ℓ⟩ l) : ∃ r, (start g,r) ∈ l := by
  obtain ⟨b,hb,he⟩ := cell ht hg ha
  have hv := h.labels.stats
  have hm := (hb.at_frame (f.wins u)).1
  obtain ⟨hi,hj,hpc⟩ := Point.mk.inj he
  rw [← congrArg₂ Slice.mk hi hj] at hv
  have hs := (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hv).1 _ hm)).1
  obtain ⟨⟨pc,r⟩,hr,eq⟩ := List.any_eq_true.mp hs
  have eq' := beq_iff_eq.mp eq
  rw [(hb.at_frame (f.wins u)).2] at eq'
  exact ⟨r,by rwa [← hpc,← eq']⟩

theorem identifies (H : History d f G) (hg : g < 2)
    (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hi : i < (runs u).length) (hpc : (x.st i).pc = start g)
    (hv : s.Valid (passes ℓ u.1) (keys ℓ) u.2)
    (h : s.Expected (Cut.inspectAll table) ℓ d (loadedBase x) u (f.wins u) l)
    (hm : (start g,call) ∈ l)
    (hs : Seen ((ℓ.prog d).env u) (x.st i) (call.map (Call.eval (s.word ℓ (loadedBase x) u.1)))) :
    ∃ a, a < passes ℓ u.1 ∧ s = ⟨a+1,keys ℓ⟩ := by
  have step := x.step (List.getElem?_eq_getElem hi)
  rw [← hpc] at hl
  cases call with
  | none =>
    obtain ⟨_,hload⟩ := took hl rfl step.fault step
    rw [hs.2 _ _ step] at hload
    simp [Instr.step,loadStep,Option.bind_eq_some_iff] at hload
  | some call =>
    have tag : call.tag = .load (.sp .shared) 4 1 := by
      obtain ⟨_,_,⟨_,hc,-⟩,_,_,hp,-⟩ := hs
      cases hc.symm.trans hl
      exact (Port.mk.inj (Option.some.inj hp)).1.symm
    have handle : Stats.handles (start g) call.tag := by
      simp [tag,Stats.handles,start,Stats.Request.pc]; omega
    obtain ⟨b,wr,hu,eq,_⟩ := (Stats.step H.book.input.decode H.book.input.contract
      hv h.labels.stats hm step.fault hs handle).2 _ _ step
    obtain ⟨ho,hj,hpc'⟩ := Point.mk.inj eq
    have hb := b.bound
    have he : b.j = keys ℓ := by
      by_contra hne
      cases wr <;> simp [Stats.Cell.request,Stats.Request.pc,start,hne] at hpc' <;> omega
    exact ⟨b.i,hu.1,by cases s; exact congrArg₂ Slice.mk ho (hj.trans he)⟩

theorem marked (H : History d f G) (hp : Page (Cut.inspectAll table) f x rows)
    (hg : g < 2) (hl : d.body[start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hi : i < (runs u).length) (hpc : (x.st i).pc = start g) :
    ∃ a, f.pos u i = mark ℓ g a := by
  obtain ⟨s,l,pc,r,hv,h,-,hm,pos,pc',seen⟩ := hp.casesAt hi
  obtain rfl := pc'.symm.trans hpc
  obtain ⟨a,-,rfl⟩ := identifies H hg hl hi hpc hv h hm seen
  exact ⟨a,pos⟩

#print axioms marked
#print axioms listed
#print axioms reached

end Lachesis.FA4.Out.Log
