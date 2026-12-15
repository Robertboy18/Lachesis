import Proofs.FA4.Allocator.Trace

/-! # The two allocator updates, surrender and publication

A single deallocation has two accesses in one stage. To distinguish
them, retain the event beside the position. The grant base is still
symbolic here, since `Val.fits` constrains it only on allocator values.
-/

namespace Lachesis.FA4.Allocator

open Lachesis.Front
open Protocol (At)
attribute [local irreducible] rectangle

variable {ℓ : KLaunch} {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {d : KDecoded} {f : Profile ℓ runs} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {c k j : Nat} {p : Point} {a : E} {x : Access Loc Empty .thread}

def Here (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (p : Point) (k : Nat) (a : E) (x : Access Loc Empty .thread) : Prop :=
  ∃ i, f.pos t i = p ∧ G.ev a = .own t (t,i) k (.acc x)

theorem Here.position (h : Here f G t p k a x) (hx : (ℓ.prog d).ExecutesUpTo runs G) :
    At f G t p k a := by
  obtain ⟨i,hp,he⟩ := h
  exact ⟨i,_,hx.own_lt he,hp,he⟩

theorem Here.fp (h : Here f G t p k a x) : G.fp a = x.fp := by
  obtain ⟨_,_,he⟩ := h
  simp [Exec.fp,he,Ev.fp]

def Lead (c : Nat) (t : Thread ℓ) : Prop := t.1.val = c ∧ t.2.val = 384

theorem Lead.unique {u : Thread ℓ} (h : Lead c t) (h' : Lead c u) : t = u :=
  Prod.ext (Fin.ext (h.1.trans h'.1.symm)) (Fin.ext (h.2.trans h'.2.symm))

theorem Lead.warp (h : Lead c t) : t.2.val/32 = 12 := by rw [h.2]

inductive Update (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (a : E) : Prop
  | take {t : Thread ℓ} {b v} (ht : Lead c t) (hv : Val.fits v b 16)
      (he : Here f G t ⟨0,0,556⟩ 2 a ⟨[.alloc c],.rmw .weak (.alloc b 16) (some (.wait (.room 16))) v⟩)
  | give {t : Thread ℓ} {v} (ht : Lead c t)
      (he : Here f G t (drain ℓ c 1106) 2 a ⟨[.alloc c],.rmw .weak .relinquish none v⟩)
  | free {t : Thread ℓ} {u v} (ht : Lead c t) (hu : Base runs t u)
      (he : Here f G t (drain ℓ c 1110) 2 a ⟨[.alloc c],.rmw .weak (.dealloc u 16) none v⟩)

inductive Span (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (a : E) : Prop
  | grant {t : Thread ℓ} {b v} (ht : Lead c t)
      (he : Here f G t ⟨0,0,556⟩ 3 a ⟨rectangle c 0 128 512,.rmw .weak (.alloc b 16) none v⟩)
  | free {t : Thread ℓ} {u v} (ht : Lead c t)
      (he : Here f G t (drain ℓ c 1110) 2 a ⟨rectangle c 0 128 512,.rmw .weak (.dealloc u 16) none v⟩)

inductive Handle (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (c : Nat) (a : E) : Prop
  | store {t : Thread ℓ} {b : Nat} (ht : Lead c t) (he : Here f G t ⟨0,0,556⟩ 4 a ⟨slot c,.write .weak (32*b)⟩)
  | load {t : Thread ℓ} {v} (hc : t.1.val = c) (hw : t.2.val / 32 = 12)
      (he : Here f G t ⟨0,0,559⟩ 0 a ⟨slot c,.read .weak .ret v⟩)

theorem Update.fp (h : Update f G c a) : G.fp a = [.alloc c] := by cases h <;> exact ‹Here ..›.fp
theorem Span.fp (h : Span f G c a) : G.fp a = rectangle c 0 128 512 := by cases h <;> exact ‹Here ..›.fp
theorem Handle.fp (h : Handle f G c a) : G.fp a = slot c := by cases h <;> exact ‹Here ..›.fp

end Lachesis.FA4.Allocator
