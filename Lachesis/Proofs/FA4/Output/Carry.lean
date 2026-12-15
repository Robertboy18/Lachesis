import Proofs.FA4.Output.Result

/-! # The incoming O row of a key block

Observe O where it is consumed, as C of the first PV product. On the
first block there is no such read. Its accumulator is +0 by `Mma.outs`,
irrespective of what previously occupied the cells. On a later block keep
the operand and its reads-from witnesses for the rescale proof.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c row : Nat} {b : Block ℓ c} {t : Thread ℓ}

def AccInput (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (b : Block ℓ c) (row : Nat) (O : Nat → Nat) : Prop :=
  ∃ (t : Thread ℓ) (n : Nat) (r : StepOut Loc), Engine f c t ∧ (runs t)[n]? = some r ∧ f.pos t n = b.mul true 0 ∧
    if b.z = 0 then
      (∀ (u j : Nat) (fp : List Loc) (v : Val), (r.unit[u]?).bind (·[j]?) ≠ some ⟨fp,.read .weak (.feed .acc) v⟩) ∧
      ∀ col < 128, O col = 0
    else
      let fp := rectangle c (baseCol true b.g) 128 128
      ∃ i e v, (r.unit[0]?).bind (·[2]?) = some ⟨fp,.read .weak (.feed .acc) v⟩ ∧
        G.ev e = .unit i ⟨fp,.read .weak (.feed .acc) v⟩ ∧
        Touch f G t (b.mul true 0) i e ∧ Acc f G t i e b true 0 ∧
        ∀ col < 128, (∃ x, G.Delivers x e (128*row+col) 32 (O col)) ∧
          v.part 32 (128*row+col) = some (O col)

theorem AccInput.zero {O : Nat → Nat} (h : AccInput f G b row O) (hz : b.z = 0) :
    ∀ col < 128, O col = 0 := by
  obtain ⟨_,_,_,-,-,-,hc⟩ := h
  rw [ite_eq_left hz] at hc
  exact hc.2

theorem History.acc_input (H : History d f G) (b : Block ℓ c) (ht : Engine f c t) (hr : row < 128) :
    ∃ O, AccInput f G b row O := by
  have hm := ht.product b true
  obtain ⟨n,hn,hp⟩ := H.reached (H.matrix.matrix.required (.inl hm))
  have hg := List.getElem?_eq_getElem hn
  have rec₀ := H.matrix.multiply hm hg hp
  let x := Matrix.product (keys ℓ) (b.mul true 0)
  have acc : x.accumulate = (b.z != 0) := by
    unfold x
    rw [b.at_mul true (by decide : 0 < 8)]
    simp [Part.op,pv]
  by_cases hz : b.z = 0
  · refine ⟨fun _ => 0,t,n,_,ht,hg,hp,?_⟩
    rw [ite_eq_left hz]
    refine ⟨?_,fun _ _ => rfl⟩
    intro u j fp v hu
    obtain ⟨_,hu,hv⟩ := Option.bind_eq_some_iff.mp hu
    rcases (rec₀.at_unit hu hv).2 with ⟨_,_,_,h,he⟩ | ⟨_,_,he⟩
    · cases he
      have hl : (fp,AsyncOperand.acc) ∈ reads t.1 x := List.mem_of_getElem? h
      simp [reads,inputFP,acc,hz,show x.aTmem = true by
        unfold x; rw [b.at_mul true (by decide : 0 < 8)]; rfl] at hl
    · cases he
  let fp := rectangle c (baseCol true b.g) 128 128
  have hd : dest t.1 x = fp := by
    unfold x
    rw [ht.cta,b.at_mul true (by decide : 0 < 8)]
    rfl
  have h₂ : (reads t.1 x)[2]? = some (fp,.acc) := by
    rw [reads,inputFP,acc,hd]
    simp [hz]
  obtain ⟨ho,u,hu,-,read,-⟩ := rec₀
  obtain ⟨v,hv⟩ := read 2 _ _ h₂
  have hb : ((runs t)[n].unit[0]?).bind (·[2]?) =
      some ⟨fp,.read .weak (.feed .acc) v⟩ := by rw [hu]; exact hv
  have own : ownAt runs t n 0 0 = some (.issue (mmaIssue x)) := by
    rw [ownAt,hg,Option.bind_some,ho]
    rfl
  obtain ⟨e,i,he,hi⟩ := H.matrix.events.unit_read hg hb own
  have ix : G.asyncOp i = some (mmaIssue x) := by simp [Exec.asyncOp,hi]
  have te : Touch f G t (b.mul true 0) i e :=
    ⟨⟨n,_,hn,hp,hi⟩,_,he,.inl ⟨hm,ix,.inl ⟨_,_,v,List.mem_of_getElem? h₂,rfl⟩⟩⟩
  have ac : Acc f G t i e b true 0 := by
    unfold x at ix
    rw [b.at_mul true (by decide : 0 < 8)] at ix
    exact ⟨ht,by decide,te.1,⟨_,te.issued,ix⟩,
      .inr ⟨by simp [Exec.operand?,Exec.acc?,he,Op.operand?],.inr ⟨rfl,hz⟩⟩⟩
  refine ⟨fun k => (v.part 32 (128*row+k)).getD 0,t,n,_,ht,hg,hp,?_⟩
  rw [ite_eq_right hz]
  refine ⟨i,e,v,hb,he,te,ac,?_⟩
  intro k hk
  obtain ⟨w,a,h,hv'⟩ := H.matrix.admitted.delivered H.sound he (rectangle_at hr hk)
  rw [H.matrix.space_cell] at h hv'
  change v.part 32 (128*row+k) = some a at hv'
  simp only [hv',Option.getD_some]
  exact ⟨⟨w,h⟩,trivial⟩

#print axioms AccInput.zero
#print axioms History.acc_input

end Lachesis.FA4.Out
