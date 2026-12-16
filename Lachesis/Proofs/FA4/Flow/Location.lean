import Proofs.FA4.Flow.Events

/-!
# Ownership of locations

Look up a location independently of the event. The same lookup covers the two
sides of a race or an overwrite, and also the two operations in a hand-off.
-/

namespace Lachesis.FA4.Cut

open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}

/-- Within shared memory the barrier words end at 240, the base address
occupies [280,284), and the tile windows begin at 3072. -/
def Uses (d : KDecoded) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (e : E) : Loc → Prop
  | .bar .. | .meet .. => True
  | .wg .. => Meetings.Join f G e
  | .alloc .. => Allocator.FromAllocator f G e
  | .cell .. => Allocator.FromAllocator f G e ∨ ∃ t p i, Matrix.Touch f G t p i e
  | .heap .. => Global.Touch d f G e
  | .byte n none _ => G.Data e ∧ ¬G.Writes e ∧ ∃ v ∈ d.params, n = v.name
  | .byte n (some (c,none)) b =>
    if b < 240 then True
    else if b < 284 then Loc.byte n (some (c,none)) b ∈ slot c ∧ Allocator.FromAllocator f G e
    else if b < 3072 then (Stats.cells ℓ).Touch f G e
    else Staging.Touch d f G e
  | _ => False

variable {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    {table : Census} {e : E} {l : Loc}

private theorem stage_use (h : Staging.Touch d f G e) (hl : G.In e l) : Uses d f G e l := by
  obtain ⟨c,n,hn,_,rfl⟩ := h.window hl
  simp only [shared,Uses]
  split_ifs <;> first | exact h | omega

private theorem sync_use (h : SyncWord l) : Uses d f G e l := by
  rcases h with h | ⟨_,_,_,rfl⟩
  · cases l <;> try exact (h trivial).elim
    · rename_i n p b
      rcases p with _ | ⟨c,_ | tid⟩ <;> try exact (h trivial).elim
      change ¬240 ≤ b at h
      simp [Uses,lt_of_not_ge h]
    · trivial
  · trivial

theorem Footprint.uses (h : Footprint d f G e) (hl : G.In e l) : Uses d f G e l := by
  cases h with
  | parameter hd hw hx =>
    obtain ⟨v,hv,b,rfl⟩ := hx _ hl
    exact ⟨hd,hw,v,hv,rfl⟩
  | sync _ hx => exact sync_use (hx _ hl)
  | register h =>
    obtain ⟨_,_,_,_,_,he⟩ := id h
    simp only [Exec.In,Exec.fp,he,Ev.fp,List.mem_singleton] at hl
    subst l
    exact h
  | alloc ha _ hx =>
    rcases hx _ hl with rfl | hz | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩
    · exact ha
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
      have := List.mem_range.mp hj
      simp only [shared,Uses]
      split_ifs <;> first | exact ⟨hz,ha⟩ | omega
    · exact Or.inl ha
    · trivial
  | matrix hm =>
    by_cases hc : ∃ c r j, l = .cell c r j
    · obtain ⟨_,_,_,rfl⟩ := hc
      exact Or.inr ⟨_,_,_,hm⟩
    exact stage_use (Staging.of_matrix hm hl (fun c r j he => hc ⟨c,r,j,he⟩)) hl
  | stage h => exact stage_use h hl
  | stats h =>
    obtain ⟨c,n,lo,hi,rfl⟩ := Stats.range h hl
    simp only [shared,Uses]
    split_ifs <;> first | exact h | omega
  | heap h =>
    obtain ⟨k,b,rfl⟩ := h.heap hl
    exact h

theorem Book.uses (h : Book (inspectAll table) d f) (he : (ℓ.prog d).Executes runs G)
    (hi : ¬G.IsInit e) (hl : G.In e l) : Uses d f G e l :=
  (h.footprint he hi).uses hl

theorem Book.scope (h : Book (inspectAll table) d f) (he : (ℓ.prog d).Executes runs G) :
    Allocator.Scope f G := by
  refine ⟨fun hi hl => h.uses he hi hl,?_,fun hi hl => h.uses he hi hl⟩
  intro a c l hi hl hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have := List.mem_range.mp hj
  have hu := h.uses he hi hl
  simp only [shared,Uses,show ¬280+j < 240 from by omega,show 280+j < 284 from by omega,
    ite_false,ite_true] at hu
  exact hu.2

end Lachesis.FA4.Cut
