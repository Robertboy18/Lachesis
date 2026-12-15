import Proofs.FA4.Output.Result

/-! # The QK reduction, by induction on its piece index -/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix
open Lachesis.Float (f16 f32)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j row col w : Nat} {b : Block ℓ c} {t : Thread ℓ}
  (H : History d f G)

include H

/-- At every prefix the cell is the chain of measured dot products on the
launch words. The induction hypothesis is used at the C operand only. -/
theorem score_piece (hv : TileShape ℓ d) (ht : Engine f c t)
    (hrow : row < 128) (hcol : col < 128) (hj : j < 8)
    (h : scoreBits d b row col (j+1) = some w) : AccWord f G b false j row col w := by
  induction j using Nat.strong_induction_on generalizing w with
  | h j ih =>
    unfold scoreBits at h
    rw [Numerics.chain] at h
    obtain ⟨acc,prev,step⟩ := Option.bind_eq_some_iff.mp h
    have hm := ht.mul b false hj
    obtain ⟨n,hn,hp⟩ := H.reached (H.matrix.matrix.required (.inl hm))
    have hr := List.getElem?_eq_getElem hn
    let x := Matrix.product (keys ℓ) (b.mul false j)
    let Q : Staging.Batch ℓ := ⟨b.tile,0,.q b.g,b.hg,rfl⟩
    let K : Staging.Batch ℓ := ⟨b.tile,b.z,.kv false,b.hz⟩
    obtain ⟨ho,u,hu,-,read,D,hD⟩ := H.matrix.multiply hm hr hp
    have issue : ownAt runs t n 0 0 = some (.issue (mmaIssue x)) := by
      rw [ownAt,hr,Option.bind_some,ho]
      rfl
    have input {i : Nat} {fp : List Loc} {op : AsyncOperand}
        (hl : (reads t.1 x)[i]? = some (fp,op)) :
        ∃ v, ((runs t)[n].unit[0]?).bind (·[i]?) = some ⟨fp,.read .weak (.feed op) v⟩ := by
      rw [hu]
      exact read _ _ _ hl
    have dest₀ : ((runs t)[n].unit[0]?).bind (·[(reads t.1 x).length]?) =
        some ⟨dest t.1 x,.write .weak D⟩ := by rw [hu]; exact hD
    obtain ⟨A,hA⟩ := input (i := 0) (fp := tileBytes t.1 (kMajor Q.base j) false)
      (op := .src) (by unfold x; rw [b.at_mul false hj]; rfl)
    obtain ⟨B,hB⟩ := input (i := 1) (fp := tileBytes t.1 (kMajor K.base j) false)
      (op := .src) (by unfold x; rw [b.at_mul false hj]; rfl)
    have ha := H.staged hv ht hj hr hp issue (a := Q) rfl (.inl ⟨rfl,rfl⟩) hA hrow
    have hb := H.staged hv ht hj hr hp issue (a := K) rfl (.inr ⟨rfl,rfl⟩) hB hcol
    obtain ⟨v,v',d₀,a₀,b₀,id₀,en,cs,hx,hs⟩ := H.qk_step ht hj hr hp
    rw [b.at_mul false hj] at hx
    let y := Part.op ⟨false,b.g,j⟩ (keys ℓ) b.tile b.z
    have hf : y.arith ((ℓ.prog d).env t).arch =
        some (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300⟩ Numerics.blackwell) := by
      change y.arith ℓ.arch = _
      rw [H.book.input.contract.arch]
      rfl
    have rows : y.rows = List.range y.m := by
      simp [Mma.rows,Mma.dRow,y,Part.op,qk,Matrix.shape,List.getD]
    have pair : ((ℓ.prog d).env t).pair = none := by
      change (ℓ.env d t.1 t.2).pair = none
      simp [KLaunch.env,Front.threadEnv,(single_of H.book.input.decode).2]
    refine H.emits ht hj hr hp issue dest₀ hrow hcol ?_
    refine Mma.cell (row := row) (col := col) (c := acc)
      (a := fun i => inputWord d Q c row (16*j+i))
      (b := fun i => inputWord d K c col (16*j+i))
      pair hx hs hf rows hrow hcol hA hB dest₀ ha hb ?_ step
    cases j with
    | zero =>
      change acc = 0
      exact (Option.some.inj prev).symm
    | succ j =>
      have prior := ih j (by omega) (by omega) prev
      obtain ⟨C,hC⟩ := input (i := 2) (fp := dest t.1 x) (op := .acc)
        (by unfold x; rw [b.at_mul false hj]; rfl)
      exact ⟨C,_,_,hC,H.next_acc ht hj hr hp issue hC hrow hcol prior⟩

#print axioms score_piece

end Lachesis.FA4.Out.History
