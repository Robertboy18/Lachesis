import Proofs.FA4.Output.Correction.RF

/-! # The C operand within PV

At the boundary use the same first product that witnessed `AccInput`.
Inside the block the previous product wrote the last version of this
cell before the read. Its value is fixed even though C and D share an issue.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c j n row col w : Nat} {b : Block ℓ c} {t : Thread ℓ} {r : StepOut Loc}
  {O : Nat → Nat}

theorem pv_c (H : History d f G) (hO : AccInput f G b row O)
    (prior : match j with
      | 0 => O col = w
      | l+1 => AccWord f G b true l row col w)
    (ht : Engine f c t) (hj : j < 8)
    (hr : (runs t)[n]? = some r) (hp : f.pos t n = b.mul true j)
    (ho : ownAt runs t n 0 0 = some (.issue (mmaIssue (Matrix.product (keys ℓ) (b.mul true j)))))
    (hrow : row < 128) (hcol : col < 128) :
    if (Part.op ⟨true,b.g,j⟩ (keys ℓ) b.tile b.z).accumulate then
      ∃ (C : Val) (fp : List Loc) (op : AsyncOperand),
        (r.unit[0]?).bind (·[2]?) = some ⟨fp,.read .weak (.feed op) C⟩ ∧
          C.part 32 (128*row+col) = some w
    else w = 0 := by
  cases j with
  | zero =>
    change O col = w at prior
    subst w
    by_cases hz : b.z = 0
    · simpa [Part.op,pv,hz] using hO.zero hz col hcol
    obtain ⟨u,m,r',hu,hr',hp',hc⟩ := hO
    obtain rfl := ht.eq hu
    obtain rfl := f.inj (List.getElem?_eq_some_iff.mp hr).1
      (List.getElem?_eq_some_iff.mp hr').1 (hp.trans hp'.symm)
    cases hr.symm.trans hr'
    rw [ite_eq_right hz] at hc
    obtain ⟨_,_,v,hc,-,-,-,hval⟩ := hc
    rw [ite_eq_left (by simp [Part.op,pv,hz])]
    exact ⟨v,_,_,hc,(hval col hcol).2⟩
  | succ j =>
    change AccWord f G b true j row col w at prior
    obtain ⟨u,q,x,tx,ax,hx,lx,val⟩ := prior
    let m := Matrix.product (keys ℓ) (b.mul true (j+1))
    have h₂ : (reads t.1 m)[2]? = some (dest t.1 m,.acc) := by
      unfold m
      rw [b.at_mul true hj]
      simp [reads,inputFP,Part.op,pv]
    obtain ⟨-,_,hu,-,read,-⟩ := H.matrix.multiply (ht.mul b true hj) hr hp
    obtain ⟨C,hC⟩ := read _ _ _ h₂
    have recC : (r.unit[0]?).bind (·[2]?) = some
        ⟨dest t.1 m,.read .weak (.feed .acc) C⟩ := by rw [hu]; exact hC
    obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hr recC ho
    have iss : G.asyncOp i = some (mmaIssue m) := by simp [Exec.asyncOp,hi,m]
    have te : Touch f G t (b.mul true (j+1)) i e :=
      ⟨⟨n,_,(List.getElem?_eq_some_iff.mp hr).1,hp,hi⟩,_,he,
        .inl ⟨ht.mul b true hj,iss,.inl ⟨_,_,_,List.mem_of_getElem? h₂,rfl⟩⟩⟩
    have ac : Acc f G t i e b true (j+1) := by
      unfold m at iss
      rw [b.at_mul true hj] at iss
      exact ⟨ht,hj,te.1,⟨_,te.issued,iss⟩,.inr
        ⟨by simp [Exec.operand?,Exec.acc?,he,Op.operand?],.inl (by omega)⟩⟩
    have le : (G.fp e)[128*row+col]? = some (.cell c row (baseCol true b.g+col)) := by
      unfold m at he
      rw [Exec.fp,he,ht.cta,b.at_mul true hj]
      exact rectangle_at hrow hcol
    have rf := H.pv_rf ax (.inl ac) tx te hx (by simp [Exec.Reads,Exec.acc?,he,Op.reads])
      (List.mem_of_getElem? lx) (List.mem_of_getElem? le) (by omega)
    have del : G.Delivers x e (128*row+col) 32 w :=
      ⟨_,_,rf,lx,le,by rw [H.matrix.space_cell]; rfl,val⟩
    rw [ite_eq_left (by simp [Part.op,pv])]
    exact ⟨C,_,_,recC,del.operand H.matrix.admitted H.valid he⟩

#print axioms pv_c

end Lachesis.FA4.Out.History
