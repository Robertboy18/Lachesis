import Proofs.FA4.Flow.Location

/-!
# When no LSE store fires

With one query block and query count 0xffffffff, the comparisons at
K:5444–5461 see −1 and −129. Use the checked paths to exclude the stores
for every correction lane, then the footprint partition to exclude every
other write to an LSE byte.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.Flow Cut

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
    {f : Profile ℓ runs} {table : Census} {E : Type}
    {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {e : E}

private theorem skips (h : seqQ ℓ = 0xffffffff) (hb : blocks ℓ = 1)
    (s : Slice) (base c t k : Nat) : s.guardRow ℓ base c t k = true := by
  have row : rowBase.eval (s.word ℓ base c) = 0 := by
    change (query ℓ (work ℓ c (s.o-1)) <<< 8) % 2^32 = 0
    rw [query,hb,Nat.mod_one]
    rfl
  have param (a j : Nat) : (paramTerm a 0 j).eval (s.word ℓ base c) = paramWord ℓ a 0 j :=
    eval_param ℓ (Cut.vars ℓ base c (s.o-1) s.j) a 0 j
  have seq : paramWord ℓ 262144 0 4 = seqQ ℓ := rfl
  have hr : toInt 32 (t%128) = ((t%128 : Nat) : Int) := by
    simp only [toInt,Nat.mod_eq_of_lt (by omega : t%128 < 2^32),
      ite_eq_left (by omega : t%128 < 2^(32-1))]
  by_cases hk : k = 0 <;>
    simp only [Slice.guardRow,skipRow,hk,↓reduceIte,Term.eval,param,seq,h,row,AluOp.apply,
      Cmp.on,Cmp.test,hr,decide_eq_true_eq]
  · change (if (-1 : Int) ≤ ↑(t%128) then 1 else 0 : Nat) != 0
    rw [ite_eq_left (show (-1 : Int) ≤ ↑(t%128) by omega)]; rfl
  · change (if (-129 : Int) ≤ ↑(t%128) then 1 else 0 : Nat) != 0
    rw [ite_eq_left (show (-129 : Int) ≤ ↑(t%128) by omega)]; rfl

private theorem no_row (book : Book (inspectAll table) d f)
    (h : seqQ ℓ = 0xffffffff) (hb : blocks ℓ = 1)
    {l : Loc} (hl : G.In e l) (row : Global.Row d f G e) : False := by
  obtain ⟨t,n,i,k,ls,v,_,hpos,hr,_,hw⟩ := row
  obtain ⟨_,hw',_⟩ := hw _ hl
  have hk : k < 2 := by have := hw'.2.1; omega
  obtain ⟨x,b,page⟩ := book.pages t
  obtain ⟨s,l,pc,c,_,hex,_,hm,he,hpc,hseen⟩ := page.casesAt (List.getElem?_eq_some_iff.mp hr).1
  cases c with
  | none => cases hseen.2 _ _ (x.step hr)
  | some c =>
    change Seen _ _ (some (c.eval (s.word ℓ (loadedBase x) t.1))) at hseen
    obtain ⟨instr,ds,⟨g,hcode,_⟩,args,data,hport,-⟩ := hseen
    change d.body[(x.st n).pc]? = some (g,instr) at hcode
    rw [hpc] at hcode
    have ep := congrArg Point.pc (he.symm.trans hpos)
    dsimp only [Slice.pos] at ep
    -- The position comes from Global.Row. Check only the decoded instruction kind.
    have htag : ((decodeKernelText text).toOption.bind fun d =>
        (d.body[pc]?.bind (fun p => Flow.port p.2)).map (·.tag)) = some (.store .global 4 1) := by
      rw [ep]
      generalize hj : k = j at hk ⊢
      clear hj
      revert j
      native_decide
    rw [book.input.decode] at htag
    simp only [Except.toOption,Option.bind_some,hcode,hport,Option.map_some,
      Option.some.injEq,Call.eval] at htag
    obtain ⟨a,b,hlegal,hcheck⟩ := hex
    have chk : Cut.lse (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) a b pc c :=
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 _ hm
    simp only [Cut.lse,htag,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Slice.frame,
      List.any_eq_true,Bool.not_eq_true'] at chk
    obtain ⟨⟨⟨hst,ht⟩,ht'⟩,j,_,⟨_,hg⟩,_⟩ := chk
    obtain ⟨rfl,rfl⟩ := hlegal.2 hst (of_decide_eq_true ht) (of_decide_eq_true ht')
    simp [skips h hb] at hg

/-- A byte that the output specification assigns to an LSE row has no
noninitial writer, including writes from the O tensor map. -/
theorem skipped_init (book : Book (inspectAll table) d f) (he : (ℓ.prog d).Executes runs G)
    (h : seqQ ℓ = 0xffffffff) (hb : blocks ℓ = 1)
    {t r m i j : Nat} (hm : Output.Writes ℓ d (.lse t r) m)
    (ha : ℓ.allocLoc 1 m = some (.heap i j)) (hw : G.Writes e) (hl : G.In e (.heap i j)) :
    G.wv e = ℓ.init d (.heap i j) := by
  by_cases hi : G.IsInit e
  · obtain ⟨l,v,hv⟩ := hi
    simp only [Exec.In,Exec.fp,hv,List.mem_singleton] at hl
    subst l
    rw [Exec.wv,hv,he.initial_value hv]
    rfl
  have touch : Global.Touch d f G e := book.uses he hi hl
  cases touch with
  | input z => exact (z.no_write hw).elim
  | shipped z =>
    obtain ⟨_,_,_,_,hw',ha'⟩ := z.output hl
    obtain rfl := allocLoc_inj ha ha'
    exact (book.input.contract.o_lse hw' hm).elim
  | row z => exact (no_row book h hb hl z).elim

#print axioms skipped_init

end Lachesis.FA4.Out
