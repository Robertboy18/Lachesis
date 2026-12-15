import Proofs.FA4.Output.Correction.RF
import Proofs.FA4.Output.PV.Lane

/-!
# Which value starts the next block's PV chain

The candidate writer is either the last product with no intervening
store or the rescale store itself. Ordering from the two adjacent
blocks excludes all other writers at the cell.
-/

namespace Lachesis.FA4.Out.History

open Lachesis.Front Lachesis.FA4.Matrix

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {c row col pos v : Nat} {b : Block ℓ c}
  {t u : Thread ℓ} {i w q r : E} {p p' : Point} {O : Nat → Nat} (H : History d f G)

include H

private theorem carry_rf (hz : b.z + 1 < keys ℓ)
    (src : (Acc f G t i w b true 7 ∧
      ∀ ⦃t' i' x' j⦄, Move f G t' i' x' b j .rescaleSt row col → False) ∨
      ∃ j, Move f G t i w b j .rescaleSt row col)
    (a : Acc f G u q r (b.next hz) true 0)
    (tw : Touch f G t p i w) (tr : Touch f G u p' q r)
    (hw : G.Writes w) (hr : G.Reads r)
    (hl : G.In w (.cell c row col)) (hl' : G.In r (.cell c row col))
    (hcol : baseCol true b.g ≤ col ∧ col < baseCol true b.g+128) :
    G.rf w (.cell c row col) r := by
  have hn : (b.next hz).phase = b.phase + 1 := by simp [Block.phase,Block.next,Nat.add_assoc]
  have hlt : b.phase < (b.next hz).phase := by omega
  refine H.matrix_rf tw tr hw hr hl hl' ?_ ?_
  · rcases src with ⟨ac,-⟩ | ⟨_,am⟩
    · exact ac.pipe H.matrix a tw tr (.inl hw) rfl (Block.mul_before true hlt)
    · exact (am.before_pv H.matrix tw.body rfl a rfl hlt).base tr.body tr.issued
  intro v y x a₀ tx hx lx ne
  obtain ⟨-,ho,hg⟩ := (dest_interval (isO := true) b.hg).mp hcol
  obtain ⟨-,-,b',hg',access⟩ := tx.cell lx
  rw [ho] at access
  have hg := hg.trans hg'.symm
  rcases access with ⟨k,ax⟩ | ⟨he,-⟩ | ⟨k,op,hop,ax⟩
  · rcases le_or_gt b'.phase b.phase with hp|hp
    · left
      rcases src with ⟨ac,-⟩ | ⟨_,am⟩
      · rcases hp.lt_or_eq with h|h
        · exact ax.pipe H.matrix ac tx tw (.inl hx) hg.symm (Block.mul_before true h)
        obtain rfl := Block.phase_inj hg h.symm
        rcases (show k ≤ 7 by have := ax.piece; omega).lt_or_eq with h|rfl
        · exact ax.pipe H.matrix ac tx tw (.inl hx) rfl (b.mul_lt true h)
        · exact (ne ((ax.same H.matrix ac tx tw lx hl).2 hx hw)).elim
      · exact ((am.published H.matrix ax.engine).acc ax tx.body hg.symm hp).base tw.body tw.issued
    right
    rcases (show (b.next hz).phase ≤ b'.phase by omega).lt_or_eq with h|h
    · exact .inl (a.pipe H.matrix ax tr tx (.inr hx) hg (Block.mul_before true h))
    obtain rfl := Block.phase_inj (b := b.next hz) hg h
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · exact .inr (a.dep H.matrix ax tr tx hl' lx hr hx)
    · exact .inl (a.pipe H.matrix ax tr tx (.inr hx) rfl ((b.next hz).mul_lt true hk))
  · contradiction
  · obtain rfl := output_writer ax tx hx hop
    rcases Nat.lt_trichotomy b'.phase b.phase with hp|hp|hp
    · left
      rcases src with ⟨ac,-⟩ | ⟨_,am⟩
      · exact (ax.before_pv H.matrix tx.body rfl ac hg.symm hp).base tw.body tw.issued
      · exact H.correction_pipe ax am tx tw rfl hg.symm hp.le (fun _ => hp)
    · obtain rfl := Block.phase_inj hg hp.symm
      rcases src with ⟨-,hs⟩ | ⟨j,am⟩
      · exact (hs ax).elim
      have eq : j = k := by
        have h₁ := ax.cols
        have h₂ := am.cols
        simp [Lane.col,Lane.n] at h₁ h₂
        omega
      subst k
      exact (ne (H.same_lane ax am tx tw hx hw lx hl)).elim
    · exact .inr (.inl (((ax.published H.matrix a.engine).acc a tr.body hg
        (by omega)).base tx.body tx.issued))

/-- A word delivered to the first PV of the next block. Its position
in the source is the rectangle index for D, zero for a lane store. -/
theorem carry (hz : b.z + 1 < keys ℓ) (hr : row < 128) (hc : col < 128)
    (o : AccInput f G (b.next hz) row O) (tw : Touch f G t p i w) (hw : G.Writes w)
    (fp : (G.fp w)[pos]? = some (.cell c row (baseCol true b.g + col)))
    (vp : (G.wv w).part 32 pos = some v)
    (src : (Acc f G t i w b true 7 ∧
      ∀ ⦃t' i' x' j⦄, Move f G t' i' x' b j .rescaleSt row (baseCol true b.g + col) → False) ∨
      ∃ j, Move f G t i w b j .rescaleSt row (baseCol true b.g + col)) :
    O col = v := by
  obtain ⟨_,_,_,-,-,-,o⟩ := o
  rw [ite_eq_right (show (b.next hz).z ≠ 0 from Nat.succ_ne_zero _)] at o
  obtain ⟨q,r,z,-,ev,tr,ac,h⟩ := o
  have fi : (G.fp r)[128*row+col]? = some (.cell c row (baseCol true b.g + col)) := by
    rw [Exec.fp,ev]
    exact rectangle_at hr hc
  have rf := H.carry_rf hz src ac tw tr hw (by simp [Exec.Reads,Exec.acc?,ev,Op.reads])
    (List.mem_of_getElem? fp) (List.mem_of_getElem? fi) (by omega)
  have dv : G.Delivers w r (128*row+col) 32 v :=
    ⟨_,_,rf,fp,fi,by rw [H.matrix.space_cell]; rfl,vp⟩
  exact Option.some.inj ((h col hc).2.symm.trans (dv.operand H.matrix.admitted H.valid ev))

#print axioms carry

end Lachesis.FA4.Out.History
