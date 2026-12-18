import Proofs.FA4.Output.Soft.Window
import Proofs.Kit.Value.Registers.Route

/-!
# The back edge preserves the two row statistics

Both possible continuations lead to a labelled barrier. A return to the S
loads passes the loop barrier, an exit to the tile suffix passes the final
barrier. The protocol trace distinguishes the alternatives, so a later
block cannot see an earlier block's registers through an extra iteration.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc decodeKernelText)
open Lachesis.FA4.Matrix (Block Soft)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Block ℓ c} {x : ThreadTape d runs t} {m a sum : Nat}
  {i j w : Nat} {inspect : Cut.Inspection} {rows : List Cut.Row}

private theorem labeled (tr : Protocol.Trace d f) (hj : j+1 < (runs t).length)
    (hc : d.body[(x.st j).pc]? = some (none,.bar (.reg 786) (.imm 64) .arrive)) :
    role ℓ t.1 t.2 (f.wins t) (f.pos t j) ≠ none := by
  intro hn
  have hr := List.getElem?_eq_getElem (show j < (runs t).length by omega)
  have he := tr.records hr
  rw [hn] at he
  obtain ⟨⟨mt,u,v⟩,hg⟩ := took hc rfl (x.fault_free (by omega)) (x.step hr)
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.bind_some] at hg
  obtain ⟨id,_,k,_,n,_,hstep⟩ := hg
  rcases meetStep_cases hstep with ⟨_,ha,_⟩ | ⟨_,_,ha⟩
  · rw [ha] at he
    have hh := he.1 _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
      _ (List.mem_singleton_self _)
    exact hh.2
  · have := x.fault_free hj
    rw [ha] at this
    contradiction

private def start (tail : Bool) := if tail then 3449 else 2533
private def barrier (tail : Bool) := if tail then 3451 else 2742

private def bracket (d : KDecoded) (tail : Bool) : Bool :=
  let p := start tail
  let q := barrier tail
  d.body[p]?.any (fun l => !Warp.isBranch l.2) &&
  Tape.straight d.body (p+1) (q-(p+1)) &&
  d.body[q]? == some (none,.bar (.reg 786) (.imm 64) .arrive)

private theorem bracketed (hd : decodeKernelText text = .ok d) (p : Bool) : bracket d p := by
  have h : (decodeKernelText text).toOption.map (fun d => [false,true].all (bracket d)) =
      some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) p (by cases p <;> simp)

private theorem barred (hw : Window b f x w) (hd : decodeKernelText text = .ok d)
    (hp : Cut.Page inspect f x rows) (hb : Soft b t) (tr : Protocol.Trace d f)
    (hi : i < (runs t).length) (hpos : f.pos t i = b.afterKey 2533)
    (tail : Bool) (hwj : w < j) (hji : j < i) (hpc : (x.st j).pc = start tail) : False := by
  have hpi : (x.st i).pc = 2533 := by rw [location hp hi,hpos]; rfl
  have hh := bracketed hd tail
  simp only [bracket,Bool.and_eq_true,beq_iff_eq] at hh
  obtain ⟨⟨hf,hc⟩,hb'⟩ := hh
  obtain ⟨g,z,hl,_,hs,_⟩ := x.next (i := j) (by omega)
  change d.body[_]? = _ at hl
  rw [hpc] at hl
  have hs' := hs (by simpa [hl] using hf)
  rw [hpc] at hs'
  have hle : j+1 < i := by
    have hne : j+1 ≠ i := fun he => by rw [he,hpi] at hs'; cases tail <;> simp [start] at hs'
    omega
  obtain ⟨hbound,hpcs,_⟩ := x.span hc hle hi hs' (by
    rw [hpi]
    cases tail <;> simp [start,barrier]; omega)
  let u := j+1+(barrier tail - (start tail+1))
  have hpu : (x.st u).pc = barrier tail := by
    exact (hpcs _ le_rfl).trans (Nat.add_sub_of_le (by cases tail <;> decide))
  have hui : u < i := by
    have hne : u ≠ i := fun he => by rw [he,hpi] at hpu; cases tail <;> simp [barrier] at hpu
    exact lt_of_le_of_ne hbound hne
  have hu := lt_trans hui hi
  have hlo := f.mono hu (show w < u by unfold u; omega)
  have hhi := f.mono hi hui
  rw [hw.pos] at hlo
  rw [hpos] at hhi
  have he := (location hp hu).symm.trans hpu
  change Point.Lt _ _ at hlo hhi
  have hpos' : f.pos t u = b.atKey (barrier tail) ∧ waitPC (b.z == 0) < barrier tail := by
    have : 2533 < barrier tail := by cases tail <;> decide
    generalize f.pos t u = q at he hlo hhi ⊢
    cases q
    simp only [Point.Lt,Block.atKey,Block.afterKey,Point.mk.injEq] at he hlo hhi ⊢
    omega
  apply labeled (j := u) (x := x) tr (by omega) (by rwa [hpu])
  have ht : t.2.val < 256 := by have := hb.group; have := b.hg; omega
  have hz := b.hz
  have hn : b.tile+1 ≤ passes ℓ c := b.ht
  rw [hpos'.1]
  simp only [role,roleAt,siteAt,Block.atKey,Nat.succ_ne_zero,hb.cta,hn,↓reduceIte,Site.tile,ht]
  have hl := hpos'.2
  cases tail
  · have : b.z = 0 := by
      by_contra hne
      simp [barrier,waitPC,hne] at hl
    simp [Site.stage,barrier,this]
  · simp [Site.stage,barrier,hz.ne]

private def inside (p : Bool) (k : Nat) : Bool :=
  (2531 ≤ k && k < 2533) || if p then 2527 ≤ k && k < 2531 else 3443 ≤ k && k < 3449

private def target (k : Nat) : Bool := k == 2533 || k == 3449

private def saved (p : Bool) (k : Nat) :=
  if (2531 ≤ k && k ≤ 2533) || (!p && 3448 ≤ k) then [2458] else [1588]

private theorem carries (hd : decodeKernelText text = .ok d) (p : Bool) :
    Tape.routes d.body (inside p) target (saved p) ∧
    Tape.routes d.body (inside p) target (fun _ => [2456]) := by
  have h : (decodeKernelText text).toOption.map (fun d => [false,true].all fun p =>
      Tape.routes d.body (inside p) target (saved p) &&
      Tape.routes d.body (inside p) target (fun _ => [2456])) = some true := by native_decide
  rw [hd] at h
  exact Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp (Option.some.inj h) p (by cases p <;> simp))

private theorem Window.before (hw : Window b f x w) (hi : i < (runs t).length)
    (hp : Cut.Page inspect f x rows) (hpos : f.pos t i = b.afterKey 2533) :
    w + length (b.z == 0) < i := by
  have hle : w < i := by
    apply (f.lt hw.lt hi).mp
    rw [hw.pos,hpos]
    exact .inr ⟨rfl,.inl (Nat.lt_succ_self _)⟩
  by_contra! h
  have hpc := hw.pc (i-w) (by omega)
  rw [Nat.add_sub_of_le hle.le,location hp hi,hpos] at hpc
  cases hz : (b.z == 0) <;> rw [hz] at h hpc <;>
    simp only [Block.afterKey,length,waitPC,Bool.false_eq_true,↓reduceIte] at h hpc <;> omega

theorem Exit.next (e : Exit b f x w m a sum) (hz : b.z+1 < keys ℓ) (v : Visit (b.next hz) f x i)
    (hd : decodeKernelText text = .ok d) (hp : Cut.Page inspect f x rows) (hb : Soft b t)
    (tr : Protocol.Trace d f) : Entry (b.next hz) x i m sum := by
  have hi := lt_of_le_of_lt (Nat.le_add_right _ _) v.before
  have hpos : f.pos t i = b.afterKey 2533 := by
    simpa [Block.next,Block.atKey,Block.afterKey,first,Matrix.Lane.pc] using v.atPos 0 (by omega)
  have hpi : (x.st i).pc = 2533 := by rw [location hp hi,hpos]; rfl
  let p := b.z == 0
  let j := w + length p
  have hj : j < i := e.window.before hi hp hpos
  have first : (x.st j).pc = waitPC p + length p := e.window.pc _ le_rfl
  have hstart : inside p (x.st j).pc := by rw [first]; cases p <;> decide
  have before (k) (hk : j < k) (hk' : k < i) : ¬target (x.st k).pc := by
    have lt : w < k := lt_of_le_of_lt (Nat.le_add_right ..) hk
    simp only [target,Bool.or_eq_true,beq_iff_eq]
    exact fun h => h.elim (barred e.window hd hp hb tr hi hpos false lt hk')
      (barred e.window hd hp hb tr hi hpos true lt hk')
  obtain ⟨hm,hs⟩ := carries hd p
  have hm' := (x.transport hm hj.le hi hstart before (v:=m)
    (by rw [first,show saved p (waitPC p + length p) = [1588] by cases p <;> decide]; simpa using e.max)).2
  rw [hpi,show saved p 2533 = [2458] by cases p <;> decide] at hm'
  exact ⟨hm' _ (by simp),(x.transport hs hj.le hi hstart before (v:=sum) (by simpa using e.total)).2 _ (by simp)⟩

#print axioms Exit.next

end Lachesis.FA4.Out.Softmax
