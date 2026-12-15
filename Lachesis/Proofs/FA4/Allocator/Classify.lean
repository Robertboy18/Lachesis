import Proofs.FA4.Allocator.Events

/-! # Recover the allocator action from a location in its footprint -/

namespace Lachesis.FA4.Allocator

open Lachesis.Front
open Protocol (At)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c k j row col : Nat} {p : Point} {a : E} {l : Loc}

private theorem skip_meeting {s : Lachesis.Flow.State} {v : Nat} {mt : Meet}
    {ys : List (List (Ev Loc))} {x : Ev Loc}
    (hx : ((syncEvs (ℓ.env d t.1 t.2) s v false mt ++ ys)[k]?).bind (·[j]?) = some x)
    (hl : l ∈ x.fp) (hm : ∀ c w m, l ≠ .meet c w m) :
    ∃ z, k = z+2 ∧ (ys[z]?).bind (·[j]?) = some x := by
  rcases k with _ | _ | k
  · rcases j with _ | _ | j <;> simp [syncEvs] at hx
    all_goals
      subst x
      exact (hm _ _ _ (List.mem_singleton.mp hl)).elim
  · cases j <;> simp [syncEvs] at hx
    subst x
    exact (hm _ _ _ (List.mem_singleton.mp hl)).elim
  exact ⟨k,rfl,hx⟩

set_option maxHeartbeats 800000 in
private theorem classify (h : Trace d f) (hw : ℓ.nthreads % 32 = 0)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : FromAllocator f G a)
    (hl : G.In a l) (hm : ∀ c w m, l ≠ .meet c w m) :
    ∃ c, Update f G c a ∨ Span f G c a ∨ Handle f G c a := by
  obtain ⟨t,p,k,⟨i,x,hi,rfl,he⟩,hp⟩ := ha
  obtain ⟨_,j,r,heq,hr,hx'⟩ := hx.own_at he
  cases heq
  simp only [Exec.In,Exec.fp,he] at hl
  refine ⟨t.1,?_⟩
  rcases hp with hp | hp | hp | hp
  · obtain ⟨ht,hp',s,_,mt,v,b,u,w,w',hf,rfl⟩ := h.grants hr hp
    obtain ⟨z,rfl,hz⟩ := skip_meeting (d := d) (t := t) hx' hl hm
    by_cases hd : (ℓ.env d t.1 t.2).leads = true
    · have ht' : Lead t.1 t := ⟨rfl,(ProgressPoints.lead_lane hw ht).1 hd⟩
      rcases z with _ | _ | _ | _ | _ | z <;> cases j <;> simp [grantStages,hd] at hz
      all_goals subst x
      · exact .inl (.take ht' (hf hd) ⟨i,hp',he⟩)
      · exact .inr (.inl (.grant ht' ⟨i,hp',he⟩))
      · exact .inr (.inr (.store ht' ⟨i,hp',he⟩))
      all_goals exact (hm _ _ _ (List.mem_singleton.mp hl)).elim
    simp [grantStages,hd] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact (hm _ _ _ (List.mem_singleton.mp hl)).elim
  · obtain ⟨ht,hp',v,rfl⟩ := h.load hr hp
    obtain ⟨rfl,_,rfl⟩ := (StepOut.own_one ..).mp hx'
    exact .inr (.inr (.load rfl ht ⟨i,hp',he⟩))
  · obtain ⟨ht,hp',s,mt,v,rfl⟩ := h.give hr hp
    obtain ⟨z,rfl,hz⟩ := skip_meeting (d := d) (t := t) hx' hl hm
    split at hz
    · next hd =>
      obtain ⟨rfl,_,rfl⟩ := (StepOut.own_one ..).mp hz
      exact .inl (.give ⟨rfl,(ProgressPoints.lead_lane hw ht).1 hd⟩ ⟨i,hp',he⟩)
    · simp at hz
  obtain ⟨ht,hp',u,hu,⟨s,mt,w,z,rfl⟩ | ⟨⟨l',ins,rfl⟩,_⟩⟩ := h.free hr hp
  · obtain ⟨k',rfl,hk⟩ := skip_meeting (d := d) (t := t) hx' hl hm
    split at hk
    · next hd =>
      have ht' : Lead t.1 t := ⟨rfl,(ProgressPoints.lead_lane hw ht).1 hd⟩
      cases k' <;> rcases j with _ | _ | j <;> simp at hk
      · subst x
        exact .inl (.free ht' hu ⟨i,hp',he⟩)
      · subst x
        exact .inr (.inl (.free ht' ⟨i,hp',he⟩))
    · simp at hk
  · obtain ⟨_,_,rfl⟩ := (StepOut.own_one ..).mp hx'
    exact (hm _ _ _ (List.mem_singleton.mp hl)).elim

theorem locate_word (h : Trace d f) (hw : ℓ.nthreads % 32 = 0)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : FromAllocator f G a)
    (hl : G.In a (.alloc c)) : Update f G c a := by
  obtain ⟨c',h | h | h⟩ := classify h hw hx ha hl (by simp)
  · rw [Exec.In,h.fp,List.mem_singleton] at hl
    cases hl
    exact h
  · simp [Exec.In,h.fp,mem_rectangle] at hl
  · simp [Exec.In,h.fp,slot,shared] at hl

theorem locate_cell (h : Trace d f) (hw : ℓ.nthreads % 32 = 0)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : FromAllocator f G a)
    (hl : G.In a (.cell c row col)) : Span f G c a := by
  obtain ⟨c',h | h | h⟩ := classify h hw hx ha hl (by simp)
  · simp [Exec.In,h.fp] at hl
  · rw [Exec.In,h.fp,cell_rectangle] at hl
    exact hl.1.symm ▸ h
  · simp [Exec.In,h.fp,slot,shared] at hl

theorem locate_base (h : Trace d f) (hw : ℓ.nthreads % 32 = 0)
    (hx : (ℓ.prog d).ExecutesUpTo runs G) (ha : FromAllocator f G a)
    (hl : G.In a l) (hm : l ∈ slot c) : Handle f G c a := by
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
  obtain ⟨c',h | h | h⟩ := classify h hw hx ha hl (by simp [shared])
  · simp [Exec.In,h.fp,shared] at hl
  · simp [Exec.In,h.fp,mem_rectangle,shared] at hl
  · rw [Exec.In,h.fp] at hl
    obtain ⟨j',_,hx⟩ := List.mem_map.mp hl
    simp [shared] at hx
    exact hx.1 ▸ h

end Lachesis.FA4.Allocator
