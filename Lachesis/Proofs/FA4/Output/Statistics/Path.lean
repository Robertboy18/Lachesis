import Proofs.FA4.Output.Statistics.Code
import Proofs.FA4.Output.Invariant

/-! # From the last key block to the first statistics store

The only exits after the reduction are the loop wait and the tile suffix.
The wait requires a nonfinal iteration, and the checked statistics
instruction can occur only in the suffix.
-/

namespace Lachesis.FA4.Out.Statistics

open Lachesis.Front Lachesis.Flow
open Lachesis.FA4.Matrix (Block Soft)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t : Thread ℓ} {x : ThreadTape d runs t} {rows : List Cut.Row}
  {c i j k w : Nat} {b : Block ℓ c}

theorem _root_.Lachesis.FA4.Matrix.Block.adjacent {pc : Nat} {u : Thread ℓ}
    (hi : i < (runs u).length) (hj : j < (runs u).length)
    (hpos : f.pos u i = b.afterKey pc) (hpos' : f.pos u j = b.afterKey (pc+1)) :
    i+1 = j := by
  have hlt : i < j := by
    apply (f.lt hi hj).mp
    rw [hpos,hpos']
    exact .inr ⟨rfl,.inr ⟨rfl,Nat.lt_succ_self _⟩⟩
  by_contra! hn
  have h₁ := f.mono (show i+1 < (runs u).length by omega) (Nat.lt_succ_self i)
  have h₂ := f.mono hj (show i+1 < j by omega)
  rw [hpos] at h₁
  rw [hpos'] at h₂
  change Point.Lt _ _ at h₁ h₂
  simp only [Point.Lt,Block.afterKey] at h₁ h₂
  omega

private theorem wait_role (H : History d f G)
    (hi : i < (runs t).length) (hpc : (x.st i).pc = Cut.start 0 .loop) :
    role ℓ t.1 t.2 (f.wins t) (f.pos t i) ≠ none := by
  intro ho
  obtain ⟨_,_,_,_,_,hc⟩ := wait_line H.book.input.decode
  rw [← hpc] at hc
  have hr := List.getElem?_eq_getElem hi
  have hr' := H.matrix.labels.records hr
  rw [ho] at hr'
  obtain ⟨⟨u,v⟩,h⟩ := took hc rfl (x.fault_free hi) (x.step hr)
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,he,_⟩ := h
  rw [← he] at hr'
  exact (hr'.1 _ List.mem_cons_self _ List.mem_cons_self).2

private theorem store_tail (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hi : i < (runs t).length) (hpc : (x.st i).pc = write false) :
    (f.pos t i).inner = keys ℓ := by
  obtain ⟨addr,hst⟩ := store_line hd false
  rw [← hpc] at hst
  have hr := List.getElem?_eq_getElem hi
  have hs := x.step hr
  obtain ⟨s,l,pc,c,hv,hl,_,hm,hpos,hp',hseen⟩ := hp.casesAt hi
  have hpc' := hp'.symm.trans hpc
  cases c with
  | none =>
    have he := hseen.2 _ _ hs
    obtain ⟨⟨⟩,h⟩ := took hst rfl hs.fault hs
    rw [he] at h
    simp [Instr.step,Option.bind_eq_some_iff] at h
  | some c =>
    change Seen _ _ (some (c.eval _)) at hseen
    have htag : c.tag = .store .shared 4 1 := by
      obtain ⟨z,ds,⟨_,hcode,_⟩,_,_,hport,-⟩ := hseen
      cases hcode.symm.trans hst
      exact (Port.mk.inj (Option.some.inj hport)).1.symm
    obtain ⟨slot,wr,-,he,-⟩ :=
      (Stats.step hd hc hv hl.labels.stats hm hs.fault hseen (by rw [htag]; rfl)).2 _ _ hs
    have he' := (congrArg Point.pc he).symm.trans hpc'
    rw [hpos,he]
    change slot.j = keys ℓ
    by_contra hn
    cases wr <;> simp [Stats.Cell.point,Stats.Cell.request,Stats.Request.pc,hn,write] at he'
    omega

private theorem interior (H : History d f G)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hb : Soft b t) (hz : b.z+1 = keys ℓ) (hw : Softmax.Window b f x w)
    (hj : j < (runs t).length) (hpos : f.pos t j = b.afterKey (write false))
    (hlo : w < k) (hhi : k < j) :
    (x.st k).pc ≠ Cut.start 0 .loop ∧ (x.st k).pc ≠ write false := by
  have hk := hhi.trans hj
  have h₁ := f.mono hk hlo
  have h₂ := f.mono hj hhi
  rw [hw.pos] at h₁
  rw [hpos] at h₂
  change Point.Lt _ _ at h₁ h₂
  simp only [Point.Lt,Block.atKey,Block.afterKey] at h₁ h₂
  have ho : (f.pos t k).outer = b.tile+1 := by omega
  constructor
  · intro he
    apply wait_role H hk he
    rw [Softmax.location hp hk] at he
    have hn : ¬Site.stage (keys ℓ) (f.pos t k).inner (f.pos t k).pc
        (Cut.start 0 .loop) (Cut.start 0 .tail) := by
      by_cases h : b.z = 0 <;>
        simp [Site.stage,he,Cut.start,Cut.cuts,h,Softmax.waitPC] at h₁ ⊢ <;> omega
    have ht : t.2.val < 256 := by have := hb.group; have := b.hg; omega
    have hi : b.tile+1 ≤ passes ℓ c := b.ht
    simp only [role,roleAt,siteAt,ho,hb.cta,Nat.succ_ne_zero,hi,↓reduceIte,Site.tile,ht]
    split
    · exact (hn (by assumption)).elim
    rfl
  · intro he
    have := store_tail H.book.input.decode H.book.input.contract hp hk he
    rw [Softmax.location hp hk] at he
    omega

/-- The last iteration has no following parity wait within the tile.
Consequently the short suffix preserves both words up to the stores. -/
theorem before_store (H : History d f G)
    (hp : Cut.Page (Cut.inspectAll (Cut.census d.body.toArray)) f x rows)
    (hb : Soft b t) (hz : b.z+1 = keys ℓ)
    {m a sum : Nat} (h : Softmax.Exit b f x w m a sum)
    (hj : j < (runs t).length) (hpos : f.pos t j = b.afterKey (write false))
    (extra : Bool) : (x.st j).regs (source d extra) = some (if extra then m else sum) := by
  have hw := h.window
  have hj' : w < j := by
    apply (f.lt hw.lt hj).mp
    rw [hw.pos,hpos]
    exact .inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩
  let p := b.z == 0
  let i := w + Softmax.length p
  have hi : i < j := by
    by_contra! he
    have hpc := hw.pc (j-w) (by unfold i p at he; omega)
    rw [Nat.add_sub_of_le hj'.le,Softmax.location hp hj,hpos] at hpc
    cases hz' : (b.z == 0) <;> unfold i p at he <;> rw [hz'] at he hpc <;>
      simp [Softmax.waitPC,Softmax.length,Block.afterKey,write,Stats.Request.pc] at he hpc <;> omega
  have zone (k : Nat) (hl : i ≤ k) (hu : k < j) : first p ≤ (x.st k).pc ∧ (x.st k).pc < stop p := by
    induction k,hl using Nat.le_induction with
    | base =>
      have hpc : (x.st i).pc = first p := hw.pc _ le_rfl
      rw [hpc]
      exact ⟨le_rfl,by cases p <;> decide⟩
    | succ k hl ih =>
      obtain ⟨lo,up⟩ := ih (by omega)
      obtain ⟨_,_,hline,hq,-⟩ := x.next (hu.trans hj)
      have out := successor H.book.input.decode lo up hline hq
      have ⟨a,b⟩ := interior H hp hb hz hw hj hpos (by unfold i at hl; omega) hu
      exact out.resolve_right (not_or.mpr ⟨a,b⟩)
  have keep := x.keeps (untouched H.book.input.decode p) hi.le hj zone
  exact (keep _ (by cases extra <;> simp)).trans (words H.book.input.decode h extra)

#print axioms before_store

end Lachesis.FA4.Out.Statistics
