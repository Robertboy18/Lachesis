import Proofs.FA4.Output.Log.Path
import Proofs.Kit.Value.Registers.Values

/-! # Global LSE store on the executed tape

Use the store's address operand from the traced registers and the
address theorem of the safety proof. The footprint uses allocation
lookups separately for each byte.
-/

namespace Lachesis.FA4.Out.Log

open Lachesis.Front Lachesis.Flow

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {u : Thread ℓ} {x : ThreadTape d runs u}
  {a g n c : Nat} {ls : List Loc}

private theorem footprint
    (loc : ∀ k j, (ℓ.env d u.1 u.2).locate (.sp .global) k j = ℓ.allocLoc k j)
    {addr : Nat} {fp : List (List Loc)}
    (he : ((ℓ.prog d).env u).elems (.sp .global) 4 1 addr = some fp)
    (hb : bytesAt ℓ addr 4 = some ls) : fp = [ls] := by
  change (ℓ.env d u.1 u.2).elems (.sp .global) 4 1 addr = _ at he
  unfold bytesAt at hb
  rw [Env.elems_one,Env.bytes] at he
  simp only [loc,Option.bind_eq_bind,Option.map_eq_some_iff,Option.bind_eq_some_iff,
    hb,Option.some.injEq] at he
  obtain ⟨_,⟨_,_,rfl⟩,rfl⟩ := he
  rfl

theorem scalar {cs : List Flow.Line} {k : Nat} {addr src : Src Reg} {ρ : Valuation}
    {t : Term} {b : Origin.Table} {bank : Bank}
    (loc : ∀ k j, (ℓ.env d u.1 u.2).locate (.sp .global) k j = ℓ.allocLoc k j)
    (hbytes : bytesAt ℓ a 4 = some ls)
    (seg : Origin.Segment x n cs) (hb : Flow.Holds ρ bank (x.st n))
    (hline : cs[k]? = some (none,.st .weak (.sp .global) 4 addr [src]))
    (htable : (Origin.tables (fun _ => false) cs)[k]? = some b)
    (haddr : Origin.operand bank b k addr = some t) (ht : t.eval ρ = a) :
    ∃ r z, (runs u)[n+k]? = some r ∧
      r.own[0]?.bind (·[0]?) = some (.acc ⟨ls,.write .weak z⟩) := by
  have hs := (List.getElem?_eq_some_iff.mp hline).1
  obtain ⟨b',ht',htr⟩ := seg.inputs (fun _ => false) hs.le
  cases ht'.symm.trans htable
  have hr := List.getElem?_eq_getElem (show n+k < (runs u).length from
    lt_of_lt_of_le (Nat.add_lt_add_left hs _) seg.live.1)
  obtain ⟨⟨⟩,hstep⟩ := took (seg.line hline) rfl (x.step hr).fault (x.step hr)
  simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    List.mapM_cons,List.mapM_nil,List.length_singleton,Option.some.injEq,Prod.mk.injEq] at hstep
  obtain ⟨p,hp,fp,he,_,⟨v,hv,_,rfl,rfl⟩,herr,-⟩ := hstep
  have hv' := htr.operand hb hp
  rw [haddr,fits_term] at hv'
  rw [← hv',ht] at he
  obtain rfl := footprint loc he hbytes
  exact ⟨_,_,hr,by rw [← herr]; rfl⟩

theorem record (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (ht : Matrix.Correction c u) (hg : g < 2) (ha : a < passes ℓ u.1)
    (hq : seqQ ℓ < 2^31)
    (hrow : 256*query ℓ (work ℓ u.1 a) + (128*g+u.2.val%128) < seqQ ℓ)
    (hbytes : bytesAt ℓ (lseAt ℓ (256*query ℓ (work ℓ u.1 a) + (128*g+u.2.val%128))
      (head ℓ (work ℓ u.1 a)) (batch ℓ (work ℓ u.1 a))) 4 = some ls)
    (seg : Origin.Segment x n (code d g))
    (hb : Flow.Holds (Cut.env ℓ (loadedBase x) u.1 a (keys ℓ)) (seed d u.2 (a%2)) (x.st n)) :
    Origin.Refines x n (factor d g) {arg ℓ 9 0 4} ∧
      ∃ r z, (runs u)[n+store d g]? = some r ∧
        r.own[0]?.bind (·[0]?) = some (.acc ⟨ls,.write .weak z⟩) := by
  obtain ⟨addr,s,b,hline,htable,hscale,haddr,-⟩ := header hd hg ht.group (by omega : a%2 < 2)
  constructor
  · intro w hw
    have hf := hw.fits hb
    rw [hscale,fits_term,Cut.env,eval_param] at hf
    exact hf.symm
  have hgood := guard hq hg (by omega) hrow (loadedBase x) (keys ℓ)
  have hu := (Cut.rows hc ha hg (by omega) (loadedBase x) (keys ℓ)).2.2 hgood
  exact scalar (locate_global hd ℓ u.1 u.2) hbytes seg hb hline htable haddr hu.2

#print axioms record

end Lachesis.FA4.Out.Log
