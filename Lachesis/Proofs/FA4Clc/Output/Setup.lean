import Proofs.FA4Clc.Output.Visit
import Proofs.FA4Clc.Output.Lanes
import Proofs.FA4Clc.Output.Operands

/-! # From tensor reads and the stream's registers to masked logits -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n j i k h a v : Nat} {t : Thread ℓ}

open FA4.Out.Softmax (Sources Cells)
open Flow.Barriers.Walk
open Paths (registers readings)
open Flow.Origin (Refines)

private theorem local_row (t : Nat) (ht : t < 256) :
    (AluOp.or 32).apply [(AluOp.and 32).apply [t,127],128*(t/128)] = t := by
  change ((t &&& (2^7-1)) % 2^32 ||| 2^7*(t/2^7)) % 2^32 = t
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (show t % 2^7 < 2^32 by omega),Nat.or_comm,
    ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt t (by decide : 0 < 2^7)),Nat.div_add_mod]
  omega

namespace TileRun

variable (H : TileRun w f tape G)
include H

theorem registers_at {p : FA4.Point} (home : t.1 = w.home) (hit : n < (runs t).length)
    (hp : f.pos t n = p) (mem : Paths.listed w t.2 (f.wins t) p)
    (yes : (Paths.values w t.2 (f.wins t) p).isSome) :
    (registers p.pc).mapM (((tape t).st n).val ((ℓ.prog d).env t)) =
      some (readings w t.2 p) := by
  obtain ⟨_,_,_,line,_⟩ := Warp.stepFacts ((tape t).step (List.getElem?_eq_getElem hit))
  rw [H.pc hit hp] at line
  exact H.details home hit hp mem line yes

private theorem inputs (R : AtRow w b.tile i h a) (hb : Matrix.Soft b t)
    (hi : i = 256*(i/256)+t.2.val) (V : Visit b f (tape t) n j) :
    let s := b.stage
    let r := ((tape t).st n).regs
    let A := FA4.arg ℓ 9 0 4
    r s.spec.scale = some A ∧ (s.first → r 1044 = some (cat 32 A A)) ∧
    (s ≠ .plain → ∃ idx, Stage.Inputs (tape t) n i idx s.first ∧
      toInt 32 idx = keyBlocks ℓ (i/256)-1-(b.z:Int)) := by
  have read := H.registers_at hb.home V.hit V.entry (hb.sites _).1 (by
    cases b.stage <;> rfl)
  have row : (Paths.rowTerm t.2).eval (w.view b.tile (b.z-1)) = i := by
    rw [Work.row_at H.contract R.inside rfl hb.low,← R.row,← hi]
  have idx := Work.index_at H.contract R.inside rfl b.hz
  rw [← R.row] at idx
  have first := b.first
  dsimp only
  cases hs : b.stage <;> rw [hs] at read first
  · have hz : b.z = 0 := by simpa [Stage.first] using first.symm
    simp only [Work.index,hz,ite_true] at idx
    rw [hz] at row
    let ρ := w.view b.tile (0-1)
    rw [show b.atKey Stage.peel.start = ⟨b.tile+1,0,1451⟩ by rw [Block.atKey,hz]; rfl] at read
    change ([1043,1044,4,5,1078,1057,1046,1047].map Src.reg).mapM
      (((tape t).st n).val ((ℓ.prog d).env t)) = some
      [(param 9).eval ρ,cat 32 ((param 9).eval ρ) ((param 9).eval ρ),
       (param 0).eval ρ,(param 1).eval ρ,ρ 14,Paths.queryTerm.eval ρ,
       128*(t.2.val/128),t.2.val] at read
    simp only [ρ,Work.argument,List.map_cons,List.map_nil,mapM_head,TState.val] at read
    obtain ⟨ha,hv,hq,hk,hx,hrow,hg,ht,-⟩ := read
    rw [hz]
    refine ⟨ha,fun _ => hv,fun _ => ⟨_,⟨hq,fun _ => hk,hx,?_⟩,idx⟩⟩
    have h := Refines.binary (o:=.or 32) rfl
      (Refines.binary (o:=.or 32) rfl (.binary (o:=.and 32) rfl (.reg ht) (.imm 127)) (.reg hg))
      (.binary (o:=.shl 32) rfl (.reg hrow) (.imm 8))
    rw [local_row _ hb.low] at h
    change Refines _ _ _ {i}
    rw [← row]
    exact h
  · have hz : b.z ≠ 0 := by simpa [Stage.first] using first.symm
    simp only [Work.index,hz,ite_false] at idx
    let ρ := w.view b.tile (b.z-1)
    change ([2759,4,2770,2755].map Src.reg).mapM
      (((tape t).st n).val ((ℓ.prog d).env t)) = some
      [(param 9).eval ρ,(param 0).eval ρ,(Paths.keyTerm (b.z == 1)).eval ρ,
       (AluOp.add 32).apply [(param 1).eval ρ,(Paths.rowTerm t.2).eval ρ]] at read
    simp only [ρ,Work.argument,List.map_cons,List.map_nil,mapM_head,TState.val,row] at read
    obtain ⟨ha,hq,hx,hrow,-⟩ := read
    exact ⟨ha,by simp [Stage.first],fun _ =>
      ⟨_,⟨hq,by simp [Stage.first],hx,.reg hrow⟩,idx⟩⟩
  · change [Src.reg 4454].mapM (((tape t).st n).val ((ℓ.prog d).env t)) =
      some [(param 9).eval (w.view b.tile (b.z-1))] at read
    rw [Work.argument,mapM_head] at read
    exact ⟨read.1,by simp [Stage.first],fun h => (h rfl).elim⟩

theorem sources (R : AtRow w b.tile i h a) (hb : Matrix.Soft b t)
    (hi : i = 256*(i/256)+t.2.val) (V : Visit b f (tape t) n j) {S : Nat → Nat}
    (hS : ∀ k < 128, scoreBits ℓ d i (128*(visits ℓ i-1-b.z)+k) h a 8 = some (S k)) :
    Sources b.stage.spec (tape t) n (Stage.selected ℓ i b.z S) := by
  obtain ⟨hs,hv,masked⟩ := H.inputs R hb hi V
  refine Stage.sources H.shape R.query (by rw [← H.visits_eq R]; exact b.hz) b.first
    ?_ hs hv ?_ masked
  · intro k hk v he
    apply he.tensor_eq
    intro r hr
    have word := H.qk R (row:=t.2.val%128) (by omega) (by have := hb.group; omega) hk (hS k hk)
    have pos := V.atPos (17*(k/32)) (by
      cases b.stage <;> simp [Stage.span,Stage.start,Stage.pick] <;> omega)
    rw [Stage.start,b.pick] at pos
    exact (H.delivered (op:=.score) (j:=k/32) (k:=k%32) hb.home
      ⟨b.hz,b.hg,hb.group,show k/32 < 4 by omega⟩ rfl rfl (show k%32 < 32 by omega) hk
      (by change 128*b.g+32*(k/32)+k%32 = 128*b.g+k; omega) hr pos word).2
  · intro plain
    apply Work.plain_block H.contract H.shape R.inside rfl R.query R.row _ b.hz
    unfold Block.stage at plain
    split_ifs at plain
    omega

#print axioms sources
end TileRun
end Lachesis.FA4Clc.Proof
