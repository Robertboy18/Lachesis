import Proofs.FA4Clc.Output.Setup
import Proofs.FA4.Output.Packed

/-!
# The actual score, denominator and PV chain of a visit

Only the register interface and the incoming accumulator remain to be
linked across iterations. Every output column can use the same row.
-/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n j i k h a : Nat} {t : Thread ℓ}
  {x : FA4.ThreadTape d runs t} {s : FA4.Out.Row} {P : Nat → Nat}

open FA4.Out (Row κ)
open FA4.Out.Softmax (Consumed Preserved)
open FA4.Out.Online (Frame)
open Lachesis.FA4Clc.Proof.Matrix (timeline)
open Lachesis.Float (bf16 f32)

/-- Register interface at the two ends and the store to correction. -/
structure Boundary (b : Block w) (f : Profile ℓ runs) (x : FA4.ThreadTape d runs t)
    (n j : Nat) (s : Row) : Prop where
  visit : Visit b f x n j
  start : b.z = 0 → s.old = 0xff800000 ∧ s.prev = 0 ∧ s.factor = 0x3f800000
  read : b.z ≠ 0 → (x.st n).regs b.stage.spec.old = some s.old ∧ (x.st n).regs 2746 = some s.prev
  factor : b.z ≠ 0 → (x.st (n+FA4.Out.Softmax.Graph.factor b.stage.spec+1)).regs b.stage.spec.factor = some s.factor
  max : (x.st (j+b.stage.len)).regs 1870 = some s.m
  sum : (x.st (j+b.stage.len)).regs 2746 = some s.sum

structure Iteration (H : TileRun w f tape G) (b : Block w) (t : Thread ℓ)
    (R : AtRow w b.tile i h a) (s : Row) : Prop where
  soft : Matrix.Soft b t
  registers : ∃ n j, Boundary b f (tape t) n j s
  width : s.sum < 2^32 ∧ (s.old < 2^32 → s.m < 2^32)
  input : Incoming f G b (t.2.val%128) s.O
  frame : ∀ e < 128, ∀ hu : κ bf16 (1/2^126) ℓ d (kept ℓ i) i h a ≤ 2^10,
    Frame (Values.column H.values H.shape R.query e hu) b.z s (Result f G b true (t.2.val%128) e)

namespace TileRun
variable (H : TileRun w f tape G)
include H

private theorem packed (hb : Matrix.Soft b t) (V : Visit b f (tape t) n j)
    (hc : ∀ k < 64, Consumed Stage.cast (tape t) n (b.stage.scores d) k (P (2*k)) (P (2*k+1))) :
    (timeline w f G).Packed w.home G b t Stage.cast.instruction P := by
  intro k hk
  have pos : b.stage.store (k/16) ≤ b.stage.span ∧
      b.atKey (b.stage.start+b.stage.store (k/16)) = b.lane .pack (k/16) := by
    simp only [Block.lane,← Block.pick]
    cases b.stage <;> simp [Stage.start,Stage.store,Stage.span,Stage.pick,Block.atKey] <;>
      split_ifs <;> omega
  have hp := (V.atPos _ pos.1).trans pos.2
  have hr := List.getElem?_eq_getElem (lt_of_le_of_lt (Nat.add_le_add_left pos.1 n) V.before)
  obtain ⟨q,e,z,hz,he,ht,mv⟩ := H.lane_write (op:=.pack) (j:=k/16) (k:=k%16) hb.home
    ⟨b.hz,b.hg,hb.group,show k/16 < 4 by omega⟩ rfl (show k%16 < 16 by omega) hr hp
  have check := Stage.checked H.decode b.stage
  simp only [Stage.check,Bool.and_eq_true] at check
  have hs := check.1.2
  unfold FA4.Out.Softmax.packing at hs
  obtain ⟨p,hp,rfl⟩ := V.path.tc_store (List.all_eq_true.mp hs k (List.mem_range.mpr hk)) hr hz
  obtain ⟨y,hy,hz⟩ := FA4.Out.Softmax.from_source hk hc hp
  have col : (⟨.pack,b.g,k/16⟩ : FA4.Matrix.Lane).col+k%16 = 64+128*b.g+k := by
    change 128*b.g+64+16*(k/16)+k%16 = _; omega
  rw [col] at he mv
  rw [hz] at he
  exact ⟨y,q,e,hy,ht,mv,he⟩

private theorem words (R : AtRow w b.tile i h a) (hb : Matrix.Soft b t)
    (hi : i = 256*(i/256)+t.2.val) :
    ∃ S : Nat → Nat, ∀ k < 128,
      scoreBits ℓ d i (128*(visits ℓ i-1-b.z)+k) h a 8 = some (S k) ∧
      S k < 2^32 ∧ (f32.ex false (S k)).fin = true ∧ |FA4.Out.val f32 (S k)| ≤ 8*2^36 := by
  choose S hs using fun k => Values.score_finite H.values (i:=i)
    (j:=128*(visits ℓ i-1-b.z)+k) (h:=h) (b:=a) (show 8 ≤ 8 by decide)
  refine ⟨S,fun k hk => ⟨(hs k).1,?_,by simpa using (hs k).2⟩⟩
  obtain ⟨_,_,e,-,-,-,-,part⟩ := H.qk R (row:=t.2.val%128) (by omega)
    (by have := hb.group; omega) hk (hs k).1
  cases hv : G.wv e <;> simp [hv,Val.part] at part
  rw [← part]
  exact Nat.mod_lt _ (by decide)

theorem iteration (R : AtRow w b.tile i h a) (hb : Matrix.Soft b t)
    (hi : i = 256*(i/256)+t.2.val) : ∃ s, Iteration H b t R s := by
  obtain ⟨S,hS⟩ := H.words R hb hi
  obtain ⟨n,j,V⟩ := H.visit hb
  have source := H.sources R hb hi V (S:=S) (fun k hk => (hS k hk).1)
  have check := Stage.checked H.decode b.stage
  simp only [Stage.check,Bool.and_eq_true] at check
  obtain ⟨old,m,factor,offset,P,center,reg,hP⟩ := source.probabilities V.path check.1.1.2
  have keep : Preserved (tape t) n j b.stage.start b.stage.span b.stage.wait b.stage.len :=
    FA4.Out.Softmax.preserve (f:=f) (tile:=b.tile+1) (z:=b.z) (fun hk => H.pc hk rfl)
      V.before V.atPos V.live V.waitPos V.pc (by cases b.stage <;> decide)
  obtain ⟨prev,sum,hz,hs,hrow,hm,-,ht⟩ := FA4.Out.Softmax.Sum.total (P:=P) keep V.reduction check.2
    (by cases b.stage <;> decide) (by cases b.stage <;> decide) reg (fun k hk => (hP k hk).2)
  obtain ⟨O,input⟩ := H.incoming b (row:=t.2.val%128) (by omega)
  let s : Row := ⟨old,prev,S,m,factor,offset,P,sum,O⟩
  refine ⟨s,hb,⟨n,j,V,?_,?_,fun e => reg.mul (by simp [b.first,e]),hm,ht⟩,?_,input,?_⟩
  · intro e
    have hf : b.stage.first = true := by simp [b.first,e]
    obtain ⟨_,_,_,_,ctrl,_⟩ := center
    rw [ite_eq_left hf] at ctrl
    exact ⟨ctrl.1,hz hf,ctrl.2.2.1⟩
  · intro e
    have hf : b.stage.first = false := by simp [b.first,e]
    exact ⟨reg.prev hf,hs hf⟩
  · obtain ⟨_,_,sumWord⟩ := hrow
    refine ⟨AluOp.gives_f32_lt sumWord,?_⟩
    obtain ⟨peak,_,_,⟨_,_,pick⟩,ctrl,-⟩ := center
    have fit := AluOp.gives_f32_lt pick
    change old < 2^32 → m < 2^32
    intro before
    split at ctrl
    · rw [ctrl.2.1]; exact fit
    obtain ⟨_,delta,_,-,-,-,rfl,-⟩ := ctrl
    change (if FA4.Out.Softmax.threshold.apply [delta,0xc1000000] = 0 then peak else old) < _
    split <;> assumption
  intro e he hu
  rw [b.first] at center hrow
  refine ⟨show b.z < visits ℓ i by rw [← H.visits_eq R]; exact b.hz,
    fun k hk => (hS k hk).2,fun k hk => Values.scaled_score H.values H.shape R.query hu (hS k hk).1,
    ⟨Stage.selected ℓ i b.z S,fun _ _ => rfl,center,fun k hk => (hP k hk).1⟩,hrow,?_⟩
  obtain ⟨p,hp,hl⟩ := (H.packed hb V (P:=P) (fun k hk => (hP k hk).2)).left H.facts H.valid
  refine ⟨p,hp,fun _ res => H.multiply (X:=p)
    (Y:=fun k => loaded ℓ d i 7 (128*(visits ℓ i-1-b.z)+k) e h a) (z:=O e)
      (by omega) he (fun U get => hl U rfl rfl get)
      (fun U get _ hk => H.value R he U get hk) ?_ res⟩
  intro t j n r U hj
  exact input.first U (by change (!(b.z == 0) || j != 0) = _; cases b.z <;> rfl) he hj

#print axioms iteration
end TileRun
end Lachesis.FA4Clc.Proof
