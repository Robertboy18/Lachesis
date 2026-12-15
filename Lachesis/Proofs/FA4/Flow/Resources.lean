import Proofs.FA4.Flow.Allocation

/-! # Extracting the allocator trace from the common profile -/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)
open Allocator (drain readSlot)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {inspect : Inspection} {f : Profile ℓ runs} {i pc : Nat} {r : StepOut Loc}
  {x : ThreadTape d runs t} {b : List Row} {w : Bool}

private theorem entry (h : Book inspect d f) (ht : Checks inspect d allocCheck)
    (hw : t.2.val / 32 = 12) :
    f.Prior d t ⟨0,0,556⟩ ∧ f.Prior d t (drain ℓ t.1 1106) ∧ f.Prior d t (drain ℓ t.1 1110) := by
  obtain ⟨l,hl,he⟩ := h.visit ht t _ (Slice.first_valid _ _ _)
  obtain ⟨l',hl',he'⟩ := h.visit ht t _ (Slice.last_valid _ _ _)
  have hb : (Slice.first.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)).stage = .entry := rfl
  have hz : ((Slice.last (passes ℓ t.1)).frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)).stage = .drain := by
    simp [Slice.frame,Slice.stage,Slice.last]
  exact ⟨he _ (alloc_present (pc := 556) hl hw hb (by simp)),
    he' _ (alloc_present (pc := 1106) hl' hw hz (by simp)),
    he' _ (alloc_present (pc := 1110) hl' hw hz (by simp))⟩

private theorem located (hp : Page inspect f x b) (ht : Checks inspect d allocCheck)
    (hri : (runs t)[i]? = some r) (hpc : (f.pos t i).pc = pc) (ha : resource pc) :
    t.2.val/32 = 12 ∧ f.pos t i = place ℓ t.1 pc ∧ (x.st i).pc = pc ∧
      ∃ s : Slice, b[i]? = some ⟨s,pc,some (request pc)⟩ ∧ s.pos pc = place ℓ t.1 pc ∧
        Seen ((ℓ.prog d).env t) (x.st i) (some ((request pc).eval (s.word ℓ (loadedBase x) t.1))) := by
  obtain ⟨⟨s,q,c⟩,hg,he,hq,hseen⟩ := hp.row (List.getElem?_eq_some_iff.mp hri).1
  have hq' : q = pc := (congrArg Point.pc he.symm).trans hpc
  subst q
  obtain ⟨ha',hs,-⟩ := hp.route.bounds _ (List.mem_of_getElem? hg)
  obtain ⟨l,⟨_,_,_,hl⟩,hm⟩ := hp.route.complete s hs ha'
  obtain ⟨hw,hplace,rfl⟩ := alloc_case hs (ht hl) ((hm pc c).mp (List.mem_of_getElem? hg)) ha
  exact ⟨hw,he.trans hplace,hq,s,hg,hplace,hseen⟩

theorem Book.allocator (h : Book inspect d f) (ht : Checks inspect d allocCheck) : Allocator.Trace d f := by
  have H := h.input
  refine ⟨?_,fun hw => entry h ht hw,?_,?_,?_⟩
  all_goals
    intro t i r hr hp
    obtain ⟨x,b,hb⟩ := h.pages t
    obtain ⟨hw,he,hpc,s,hg,hs,hseen⟩ := located hb ht hr hp (by decide)
    have hv := x.step hr
    have hi := (List.getElem?_eq_some_iff.mp hr).1
    have hf := x.fault_free hi
    refine ⟨hw,he,?_⟩
  · have hf' := h.nofault hr hv (c := some (request 556)) hseen (by decide) (by decide)
    exact ⟨x.st i,hpc,((allocator_effects H.decode H.contract (t := t) hf).1 hseen).2 r _ hv hf'⟩
  · obtain ⟨v,_,hr',-⟩ := ((scalar_effects H.decode H.contract (t := t) hf).1
      280 (by decide) (by decide) hseen).2 r _ hv
    exact ⟨v,hr'⟩
  · have hf' := h.nofault hr hv (c := some (request 1106)) hseen (by decide) (by decide)
    exact ⟨x.st i,((allocator_effects H.decode H.contract (t := t) hf).2.1 hseen).2 r _ hv hf'⟩
  · refine ⟨loadedBase x,hb.route.address H ht hw hg (x.live_of_lt hi) hs,?_⟩
    rcases ((allocator_effects H.decode H.contract (t := t) hf).2.2
      (loadedBase x) hseen).2 r _ hv with hfre | ⟨hf',ins,hm⟩
    · exact .inl ⟨x.st i,hfre⟩
    rw [hpc] at hm
    refine .inr ⟨⟨_,ins,hm⟩,fun v' hr' hex => ?_⟩
    have hlast := x.fault_last hi hf'
    have hx := (hb.exit ⟨v',hr',hex⟩).1
    rw [← hlast] at hx
    exact Bool.false_ne_true ((warp_exit H.decode H.contract H.run H.read hr hv hx).symm.trans hf')

end Lachesis.FA4.Cut
