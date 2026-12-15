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
    (hc : d.body[(x.st j).pc]? = some (none,.bar (.reg 786) (.imm 64) false)) :
    role ℓ t.1 t.2 (f.wins t) (f.pos t j) ≠ none := by
  intro hn
  have hr := List.getElem?_eq_getElem (show j < (runs t).length by omega)
  have he := tr.records hr
  rw [hn] at he
  obtain ⟨⟨mt,u,v⟩,hg⟩ := took hc rfl (x.fault_free (by omega)) (x.step hr)
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hg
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
  d.body[q]? == some (none,.bar (.reg 786) (.imm 64) false)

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

private def rejoin (p : Bool) := if p then 4 else 6

private def route (p : Bool) (k : Nat) :=
  if k < rejoin p then waitPC p + length p + k else 2531 + (k-rejoin p)

private def copy (p : Bool) := if p then 3 else 4

private def carry (d : KDecoded) (p : Bool) : Bool :=
  let n := rejoin p + 2
  let cs := Tape.route d.body (route p) n
  Tape.followsRoute d.body (route p) n 3449 &&
    Origin.computes cs (Origin.tables (fun _ => false) cs) (copy p) .mov [reg 1588] &&
    Origin.result cs (copy p) == .source (copy p+1) (.reg 2458) &&
    ((cs.drop (copy p+1)).all fun l => !(Warp.writesOf l.2).contains 2458) &&
    (cs.all fun l => !(Warp.writesOf l.2).contains 2456)

private theorem carries (hd : decodeKernelText text = .ok d) (p : Bool) : carry d p := by
  have h : (decodeKernelText text).toOption.map (fun d => [false,true].all (carry d)) =
      some true := by native_decide
  rw [hd] at h
  exact List.all_eq_true.mp (Option.some.inj h) p (by cases p <;> simp)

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
  let n := rejoin p + 2
  let cs := Tape.route d.body (route p) n
  have hc := carries hd p
  simp only [carry,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hr,hmov⟩,hdst⟩,hmax⟩,hsum⟩ := hc
  have hj : j < i := e.window.before hi hp hpos
  have hw : w ≤ j := Nat.le_add_right _ _
  have hpc : (x.st j).pc = route p 0 := by
    rw [route,ite_eq_left (by cases p <;> decide : 0 < rejoin p),Nat.add_zero]
    exact e.window.pc _ le_rfl
  have hin : ∀ k < n, (x.st i).pc ≠ route p k := by
    rw [hpi]
    unfold n
    cases p <;> simp only [route,rejoin,length,waitPC,Bool.false_eq_true,↓reduceIte] <;>
      intro k hk <;> split <;> omega
  have hx (u) (hu : j < u) (hu' : u ≤ i) : (x.st u).pc ≠ 3449 := by
    rcases hu'.eq_or_lt with rfl|hlt
    · simp [hpi]
    exact barred e.window hd hp hb tr hi hpos true (by omega) hlt
  obtain ⟨hle,ha,hpath⟩ := x.bridge hr hj hi hpc hin hx
  have hlen : cs.length = n := by simp [cs,Tape.route]
  have hindex : j+cs.length = i := by
    rw [hlen]
    apply Nat.le_antisymm hle
    apply Nat.le_of_not_lt
    intro hlt
    apply barred e.window hd hp hb tr hi hpos false (by omega) hlt
    exact ha.trans (by cases p <;> rfl)
  change Origin.Segment x j cs at hpath
  obtain ⟨z,hz',hresult⟩ := hpath.result hmov
  have heq : z = m := (Origin.Refines.reg e.max).mov hresult
  have hreg := (hz' m).mpr heq.symm
  rw [hdst,Origin.gives_source] at hreg
  have hm := hpath.unchanged (j := copy p+1) (r := 2458)
    (by rw [hlen]; unfold n; cases p <;> decide) hmax
  have hs := hpath.unchanged (j := 0) (r := 2456) (Nat.zero_le _) (by simpa using hsum)
  rw [hindex] at hm hs
  exact ⟨hm.trans hreg,hs.trans e.total⟩

#print axioms Exit.next

end Lachesis.FA4.Out.Softmax
