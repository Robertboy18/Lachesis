import Proofs.FA4.Output.InputCheck
import Proofs.FA4.Matrix.Projection
import Proofs.FA4.Output.Statement
import Proofs.FA4.Staging.Issue
import Proofs.FA4.Staging.Batch
import Proofs.Kit.Value.Map

/-! # Recovering a tensor load's exact box

The row, head and batch are the actual operands on the winning loader's tape. The initial K or V box is the last key block, with lower blocks visited in reverse order. A Q box stays in place through the tile.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front Lachesis.Flow
open Staging (Batch Source)
open Cut (Frame Slice)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {t : Thread ℓ} {b : Batch ℓ} {s : Slice}
  {u n base : Nat}

def inputRow (b : Batch ℓ) (c : Nat) : Nat :=
  match b.src with
  | .q g => 256 * query ℓ (work ℓ c b.i) + 128 * g
  | .kv _ => 128 * (keys ℓ - 1 - b.z)

theorem TileShape.keyCount (hv : TileShape ℓ d) : (FA4.keys ℓ : Int) = keyBlocks ℓ := by
  have hk := hv.keys
  unfold seqK at hk
  unfold FA4.keys keyBlocks toInt
  split <;> omega

private theorem signed {x : Nat} (h : x < 2^31) : toInt 32 x = x := by
  simp only [toInt, Nat.mod_eq_of_lt (show x < 2^32 by omega), show 32-1=31 by decide, ite_eq_left h]

private theorem row_eval (hc : Contract ℓ d) (hv : TileShape ℓ d)
    (ht : b.i < passes ℓ t.1) (ho : s.o = b.i+1) (hz : s.j = b.z) :
    let peel := s.stage (passes ℓ t.1) (keys ℓ) == .peel
    toInt 32 ((rowTerm peel b.src).eval (s.word ℓ base t.1)) = inputRow b t.1 := by
  dsimp only
  have he : (s.stage (passes ℓ t.1) (keys ℓ) == .peel) = decide (b.z = 0) := by
    simp only [Slice.stage,ho,hz,Nat.succ_ne_zero,not_lt.mpr (Nat.succ_le_of_lt ht),↓reduceIte]
    by_cases h : b.z = 0
    · simp [h]
    · simp only [ite_eq_right h,decide_eq_false h]; split <;> rfl
  rw [he, Slice.word,ho,hz,Nat.add_sub_cancel]
  set ρ := Cut.env ℓ base t.1 b.i b.z
  have hq := hc.query_row (work ℓ t.1 b.i)
  have hbase : Cut.rowBase.eval ρ = 256 * query ℓ (work ℓ t.1 b.i) := by
    change (query ℓ (work ℓ t.1 b.i) <<< 8) % 2^32 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : query ℓ (work ℓ t.1 b.i) * 2^8 < 2^32)]
    exact Nat.mul_comm ..
  have hm := b.valid
  unfold inputRow
  cases ha : b.src with
  | q g =>
    rw [ha] at hm
    change g < 2 ∧ b.z = 0 at hm
    simp only [rowTerm]
    split
    · rw [hbase,signed (by omega)]
      omega
    · change toInt 32 ((Cut.rowBase.eval ρ + 128) % 2^32) = _
      rw [hbase,Nat.mod_eq_of_lt (by omega),signed (by omega)]
      omega
  | kv v =>
    rw [ha] at hm
    change b.z < keys ℓ at hm
    have hk := keys_range ℓ
    have hraw : Cut.raw.eval ρ = keys ℓ := by
      change ofInt 32 (keyBlocks ℓ) = _
      rw [← hv.keyCount,ofInt_natCast,Nat.mod_eq_of_lt (by omega)]
    have hn : (if decide (b.z = 0) then Cut.km1 else
        Term.binary (.sub 32) (.binary (.add 32) Cut.raw (.lit 4294967294)) (.var 4)).eval ρ =
          keys ℓ - 1 - b.z := by
      simp only [decide_eq_true_eq]
      split
      · change (Cut.raw.eval ρ + 4294967295) % 2^32 = _
        rw [hraw]; omega
      · change ofInt 32 (↑((Cut.raw.eval ρ + 4294967294) % 2^32 : Nat) - ↑(b.z-1 : Nat)) = _
        rw [hraw]; unfold ofInt; omega
    simp only [rowTerm,Term.eval]
    rw [hn]
    change toInt 32 (((keys ℓ - 1 - b.z) <<< 7) % 2^32) = _
    rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),signed (by omega)]
    omega

private theorem source_param (a : Source) :
    (paramLayout.map Prod.fst)[a.idx]? = some ((a.idx+1)*262144) := by
  rcases a with _|(_|_) <;> simp only [Source.idx,Bool.toNat_false,Bool.toNat_true] <;> decide

/-- Locate all bytes from the checked loader call, using the clipping and paired indexing of the bulk-copy step. -/
theorem input_pairs (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hv : TileShape ℓ d)
    (H : Cut.View loadCheck d f)
    {src dst fill : List Loc} {v w : Val}
    (ho : Staging.Occurs ℓ t (f.wins t) (b.load u) (.load b.src u))
    (he : (runs t)[n]? = some (tileRec src dst (mbFp t.1 b.full) fill 16384 v w))
    (hp : f.pos t n = b.load u) :
    let z := work ℓ t.1 b.i
    ∃ m ps, mapAt ℓ d b.src.idx = some m ∧
      m.bytes [↑(64*u),↑(inputRow b t.1),↑(head ℓ z),↑(batch ℓ z)] (1024+(b.base+16384*u)) = some ps ∧
      ∀ {g a l}, (g,a) ∈ ps → (ℓ.env d t.1 t.2).locate (.sp .shared) 1 a = some l →
        match g with
        | some x => ∃ p : Nat, dst[p]? = some l ∧ ∃ y, src[p]? = some y ∧ ℓ.allocLoc 1 x = some y
        | none => l ∈ fill := by
  obtain ⟨s,l,pc,c,base,x,x',hs,hi,_,hm,hpos,_,hf,hseen,hvld,_⟩ := H.step he
  have hsite := hpos.symm.trans hp
  rw [← hsite] at ho
  have hstage := (Matrix.stageOp_iff hs).mpr ho
  have ho' : s.o = b.i+1 := congrArg Point.outer hsite
  have hz : s.j = b.z := congrArg Point.inner hsite
  have ht : b.i < passes ℓ t.1 := by rw [hsite] at ho; exact ho.2.1
  obtain ⟨hw,_,_,hu⟩ := ho.2.2.1
  have hcall : c = some (loadCall (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)) b.src u) := by
    rw [loadCheck,ite_eq_left (show (s.frame (passes ℓ t.1) (keys ℓ) t.2 (f.wins t)).t / 32 = 14 from hw)] at hi
    simpa only [hstage,beq_iff_eq] using List.all_eq_true.mp hi (pc,c) hm
  subst c
  obtain ⟨i,ds,⟨g,hcode,hon⟩,hargs⟩ := hseen
  have ha := hargs.matrix
  obtain ⟨hbase,hfull⟩ := Source.positions (w := f.wins t) hw b.src s
  simp only [loadCall,Call.eval,List.map_cons,List.map_nil,Term.eval,mapM_head,hbase,hfull] at ha
  obtain ⟨sd,ss,mb,cs,rfl,h₀,h₁,_,hcs⟩ := ha
  obtain ⟨_,hstep⟩ := took hcode hon hf hvld
  obtain ⟨m,ps,hmap,hbytes,hpair⟩ := step_cpTile_byte hstep
  have hx := congrArg (List.map (toInt 32)) (TState.map_num_of_mapM hcs)
  simp only [List.map_map,Function.comp_def] at hx
  rw [TState.num_of_val h₀,hx] at hbytes
  rw [TState.num_of_val h₁] at hmap
  have hhead : s.word ℓ base t.1 7 = head ℓ (work ℓ t.1 b.i) := by
    rw [Slice.word,ho',Nat.add_sub_cancel]; rfl
  have hbatch : s.word ℓ base t.1 8 = batch ℓ (work ℓ t.1 b.i) := by
    rw [Slice.word,ho',Nat.add_sub_cancel]; rfl
  obtain ⟨hh,hb⟩ := hc.tile_signed (hc.work_lt.mpr ht)
  have hrow := row_eval (base := base) hc hv ht ho' hz
  dsimp only at hrow
  simp only [List.map_cons,List.map_nil,Slice.frame,hrow,hhead,hbatch,
    signed (show 64*u < 2^31 by omega),signed hh,signed hb,ho',hz,Nat.add_sub_cancel] at hbytes
  refine ⟨m,ps,?_,hbytes,?_⟩
  · rw [mapAt_eq hd,source_param]
    exact hmap
  · intro g a l hg hl
    cases g <;> simpa only [KLaunch.prog,locate_global hd] using hpair hg hl

end Lachesis.FA4.Out
