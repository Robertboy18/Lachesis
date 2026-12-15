import Proofs.FA4.Output.Product

/-! # A written cell, and the next instruction's C -/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j n row col pos w : Nat} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc}
  {isO : Bool} (H : History d f G)

include H

theorem emits {D : Nat} (ht : Engine f c t) (hj : j < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul isO j)
    (ho : ownAt runs t n 0 0 = some (.issue (mmaIssue (Matrix.product (keys ℓ) (b.mul isO j)))))
    (hD : (r.unit[0]?).bind (·[pos]?) = some
      ⟨dest t.1 (Matrix.product (keys ℓ) (b.mul isO j)),.write .weak D⟩)
    (hrow : row < 128) (hcol : col < 128) (hd : (Val.num D).part 32 (128*row+col) = some w) :
    AccWord f G b isO j row col w := by
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_write hr hD ho
  have tq : Touch f G t (b.mul isO j) i e :=
    ⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,_,he,
      .inl ⟨ht.mul b isO hj,by simp [Exec.asyncOp,hi],.inr ⟨_,rfl⟩⟩⟩
  have hw : G.Writes e := by simp [Exec.Writes,Exec.acc?,he,Op.writes]
  refine ⟨t,i,e,tq,⟨ht,hj,tq.1,?_,.inl (tq.writes_none hw)⟩,hw,?_,?_⟩
  · have ix : G.asyncOp i = some (mmaIssue (Matrix.product (keys ℓ) (b.mul isO j))) :=
      by simp [Exec.asyncOp,hi]
    rw [b.at_mul isO hj] at ix
    cases isO <;> exact ⟨_,tq.issued,ix⟩
  · rw [Exec.fp,he,ht.cta,b.at_mul isO hj]
    cases isO <;> exact rectangle_at hrow hcol
  · simpa only [Exec.wv,Exec.acc?,he] using hd

theorem next_acc {v : Val} (ht : Engine f c t) (hj : j+1 < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul false (j+1))
    (ho : ownAt runs t n 0 0 =
      some (.issue (mmaIssue (Matrix.product (keys ℓ) (b.mul false (j+1))))))
    (hC : (r.unit[0]?).bind (·[2]?) = some
      ⟨dest t.1 (Matrix.product (keys ℓ) (b.mul false (j+1))),.read .weak (.feed .acc) v⟩)
    (hrow : row < 128) (hcol : col < 128) (prev : AccWord f G b false j row col w) :
    v.part 32 (128*row+col) = some w := by
  let x := Matrix.product (keys ℓ) (b.mul false (j+1))
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hr hC ho
  have ix : G.asyncOp i = some (mmaIssue x) := by simp [Exec.asyncOp,hi,x]
  have h₂ : (reads t.1 x)[2]? = some (dest t.1 x,.acc) := by
    unfold x
    rw [b.at_mul false hj]
    rfl
  have tq : Touch f G t (b.mul false (j+1)) i e :=
    ⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,_,he,
      .inl ⟨ht.mul b false hj,ix,.inl ⟨_,_,v,List.mem_of_getElem? h₂,rfl⟩⟩⟩
  have ac : Acc f G t i e b false (j+1) := by
    unfold x at ix
    rw [b.at_mul false hj] at ix
    exact ⟨ht,hj,tq.1,⟨_,tq.issued,ix⟩,.inr ⟨by simp [Exec.operand?,Exec.acc?,he,Op.operand?],
      .inl (by omega)⟩⟩
  have fp : (G.fp e)[128*row+col]? = some (.cell c row (128*b.g+col)) := by
    rw [Exec.fp,he,ht.cta,b.at_mul false hj]
    exact rectangle_at hrow hcol
  obtain ⟨_,_,_,-,h⟩ := H.score_delivers prev hcol (.inl ac) tq (by simp [Exec.Reads,Exec.acc?,he,Op.reads]) fp
  exact h.operand H.matrix.admitted H.valid he

#print axioms emits
#print axioms next_acc

end Lachesis.FA4.Out.History
