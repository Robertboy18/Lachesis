import Proofs.FA4.Output.Log.Interval
import Proofs.FA4.Output.Log.Graph
import Proofs.FA4.Output.Log.Guard

/-! # Reaching the requested log-sum-exp store

In a correction tail every guard up to this store tests an earlier
row of the same lane or this row itself. Match the sum load in that
prefix with the one from the checked statistics projection.
-/

namespace Lachesis.FA4.Out.Log

open Lachesis.Front Lachesis.Flow
open Cut (Slice Page)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u} {f : Profile ℓ runs}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c i g dst a n : Nat} {addr : Src Reg} {rows : List Cut.Row}

private theorem ready (ht : Matrix.Correction c u) (ha : a < passes ℓ u.1)
    (hr : Slice.Ready (f.wins u) x ⟨a+1,keys ℓ⟩ n) (hn : n < (runs u).length) :
    (x.st n).pc = first ∧
      Flow.Holds (Cut.env ℓ (loadedBase x) u.1 a (keys ℓ)) (seed d u.2 (a%2)) (x.st n) := by
  have hu := ht.group
  have hs : (Slice.mk (a+1) (keys ℓ)).stage (passes ℓ u.1) (keys ℓ) = .tail := by
    simp [Slice.stage,show ¬ passes ℓ u.1 < a+1 by omega,Nat.ne_of_gt (keys_range ℓ).1]
  obtain ⟨hpc,hb⟩ := hr (x.live_of_lt hn)
  constructor
  · simpa [Slice.frame,hs,first,Cut.start,Cut.cuts,show ¬u.2.val < 256 by omega,
      show u.2.val < 384 by omega] using hpc
  · simp only [Slice.frame,hs,Slice.word,show u.2.val < 480 by omega,↓reduceIte,
      Nat.add_sub_cancel] at hb
    unfold seed
    simp only [Cut.header,show ¬u.2.val < 256 by omega,show u.2.val < 384 by omega,
      ↓reduceIte] at hb ⊢
    exact hb

private theorem live (H : History d f G)
    (hp : Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows) :
    x.Live (runs u).length := by
  have he := (hp.exit (H.exits u)).1
  refine ⟨le_rfl,?_⟩
  cases h : (runs u).length with
  | zero => rw [x.start]; rfl
  | succ k =>
    rw [h] at he
    have hk := List.getElem?_eq_getElem (by omega : k < (runs u).length)
    exact warp_exit H.book.input.decode H.book.input.contract H.book.input.run
      H.book.input.read hk (x.step hk) he

theorem path (H : History d f G) (ht : Matrix.Correction c u)
    (hp : Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hg : g < 2) (hl : d.body[Normalize.start g]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hi : i < (runs u).length) (hpos : f.pos u i = mark ℓ g a) (ha : a < passes ℓ u.1)
    (hq : seqQ ℓ < 2^31)
    (hrow : 256*query ℓ (work ℓ u.1 a) + (128*g+u.2.val%128) < seqQ ℓ) :
    ∃ n, n+off g = i ∧ Origin.Segment x n (code d g) ∧
      Flow.Holds (Cut.env ℓ (loadedBase x) u.1 a (keys ℓ)) (seed d u.2 (a%2)) (x.st n) := by
  obtain ⟨n,hn,hr,hunique⟩ := tail H ht hp hg hl hi hpos ha
  have hn' := lt_of_le_of_lt hn hi
  obtain ⟨hpc,hb⟩ := ready ht ha hr hn'
  have hd := H.book.input.decode
  obtain ⟨_,_,_,hl',-,-,-,guards⟩ := header hd hg ht.group (by omega : a%2 < 2)
  have hline : ∀ ⦃k l⦄, (code d g)[k]? = some l → d.body[first+k]? = some l := by
    intro k l hk
    have hlt := (List.getElem?_eq_some_iff.mp hk).1
    simp only [code,List.length_take] at hlt
    rwa [code,List.getElem?_take_of_lt (by omega : k < store d g + 1),List.getElem?_drop] at hk
  have hcond : ∀ o ∈ Origin.conditions (code d g) (inputs d g),
      ∃ p, o = some p ∧ ∀ v, Origin.Gives x n p v → v = 0 := by
    intro o ho
    obtain ⟨p,he,j,hj,hf⟩ := guards o ho
    refine ⟨p,he,?_⟩
    intro v hv
    have hw := hv.fits hb
    rw [hf,fits_term] at hw
    exact hw.symm.trans (guard hq (by omega) (by omega) (by omega) _ _)
  obtain ⟨hs,hpcs⟩ := Origin.fallthrough x (hp.exit (H.exits u)).1 (live H hp) hn' hpc
    (code := code d g) (cut := fun _ => false) hline hcond
  have hm := (List.getElem?_eq_some_iff.mp hl').1
  have hs' := prefix_lt hd hg
  have hle : n+off g ≤ i := by
    by_contra! lt
    have hp' := hpcs (i-n) (by omega)
    rw [Nat.add_sub_of_le hn,Softmax.location hp hi,hpos] at hp'
    change Normalize.start g = _ at hp'
    rw [← start] at hp'
    omega
  exact ⟨n,hunique _ (by omega) hle ((hpcs _ (by omega)).trans (start g)),hs,hb⟩

#print axioms path

end Lachesis.FA4.Out.Log
