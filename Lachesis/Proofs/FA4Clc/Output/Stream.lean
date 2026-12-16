import Proofs.FA4Clc.Output.Scale
import Proofs.FA4.Output.Block.Advance

/-! # All the visits of a causal row, in program order -/

namespace Lachesis.FA4Clc.Proof

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread Profile)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {b : Block w} {n j i k h a v : Nat} {t : Thread ℓ}
  {s r : FA4.Out.Row} {H : TileRun w f tape G} {R : AtRow w b.tile i h a} {u : Thread ℓ} {e : Nat}

open FA4.Matrix (Lane LaneOp baseCol)
open FA4.Out (val κ)
open FA4.Out.Online (Stream)
open Lachesis.FA4Clc.Proof.Matrix (timeline)
open Lachesis.Float (bf16 f32)

theorem TileRun.output_load (H : TileRun w f tape G) (cu : Matrix.Correction w u)
    {row j k m : Nat} {op : LaneOp} (hr : u.2.val%128 = row)
    (hz : op = .rescaleLd ∧ b.z+1 < 1+w.extra b.tile ∨ op = .drain ∧ b.z+1 = 1+w.extra b.tile)
    (hj : j < 8) (hk : k < 16) (hw : Result f G b true row (16*j+k) v)
    (pos : f.pos u (n+m) = b.lane op j)
    (hg : Origin.Gives (tape u) n (.tensor m k) a) : a = v ∧ a < 2^32 := by
  subst row
  have ho : op.output = true := by rcases hz with ⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl
  have hwr : op.write = false := by rcases hz with ⟨rfl,-⟩|⟨rfl,-⟩ <;> rfl
  have hv : Lane.valid ⟨op,b.g,j⟩ (1+w.extra b.tile) u.2 b.z := by
    rcases hz with ⟨rfl,h⟩ | ⟨rfl,h⟩ <;> exact ⟨b.hz,b.hg,cu.group,hj,h⟩
  apply hg.tensor_eq
  intro z h
  exact (H.delivered (k:=k) cu.home hv hwr ho
    (by rcases hz with ⟨rfl,-⟩|⟨rfl,-⟩ <;> exact hk) (show 16*j+k < 128 by omega)
    (by rcases hz with ⟨rfl,-⟩|⟨rfl,-⟩ <;> exact Nat.add_assoc ..) h pos hw).2

theorem Iteration.rescale {hz : b.z+1 < 1+w.extra b.tile}
    (A : Iteration H (b.next hz) t R s) (ha : s.factor < 2^32)
    (he : e < 128) (hw : Result f G b true (t.2.val%128) e v)
    (hf : (f32.ex false s.factor).fin = true) (hu : val f32 s.factor ≤ 1) :
    (s.factor = 0x3f800000 ∧ s.O e = v) ∨
      (FA4.Out.Softmax.single .mul).gives [v,s.factor] (s.O e) := by
  obtain ⟨u,home,lane⟩ := H.matrix.lane (256+t.2.val%128) (by omega)
  have cu : Matrix.Correction w u := ⟨home,by omega⟩
  have hr : u.2.val%128 = t.2.val%128 := by omega
  obtain ⟨n,dst,addr,hn,hp,hl,hs⟩ := A.factor_read ha cu lane
  have check := (Scale.at_load H.decode b.hg).1
  have endAt : f.reached u (b.afterKey ((Scale.layout b.g).target+1)) := by
    obtain ⟨j,hj,eq⟩ := H.reached home (H.matrix.prior (.releaseO b home cu.group))
    refine ⟨j,hj,?_⟩
    rw [eq,Block.releaseO,ite_eq_right hz.ne]
    congr 1
    simp [FA4.Out.Rescale.Layout.target,FA4.Out.Rescale.Layout.width,
      FA4.Out.Rescale.Layout.offset,Scale.layout]
    omega
  have choice := FA4.Out.Rescale.path (site:=b.lane) (outer:=b.tile+1) (inner:=b.z+1)
    H.run check (H.active u home) (fun hk => H.pc hk rfl)
    (by rintro _ (rfl|rfl) _ <;> rfl) hn hp endAt hl hs ha hf hu
  have phase : (b.next hz).phase = b.phase+1 := by simp [Block.phase,Block.next,Nat.add_assoc]
  refine FA4.Timeline.Incoming.corrected (b:=b) (b':=b.next hz) A.input H.facts H.valid
    phase rfl (Nat.mod_lt _ (by decide : 0 < 128)) he hw check hl hs ha choice ?_ ?_ ?_
  · intro v q r k m
    obtain rfl : v = u := Prod.ext (m.cta.trans home.symm) (Fin.ext (by rw [m.owner,lane]; rfl))
    exact ⟨m.valid.2.2.2.1,m.point.reached⟩
  · rintro j k v hj hk rfl pos hg
    exact H.output_load cu hr (.inl ⟨rfl,hz⟩) hj hk hw pos hg
  rintro j k l r hj hk rfl hit pos
  have hv : Lane.valid ⟨.rescaleSt,b.g,j⟩ (1+w.extra b.tile) u.2 b.z :=
    ⟨b.hz,b.hg,cu.group,hj,hz⟩
  have col : (⟨.rescaleSt,b.g,j⟩ : Lane).col+k = baseCol true b.g+(16*j+k) :=
    Nat.add_assoc ..
  have sent := H.lane_write (k:=k) home hv rfl hk hit pos
  dsimp only at sent
  rw [col,hr] at sent
  exact sent

/-- Each induction step uses the next iteration's factor and input
together. The same softmax row justifies all 128 output columns. -/
theorem TileRun.stream (H : TileRun w f tape G) (R : AtRow w b.tile i h a)
    (hb : Matrix.Soft b t) (hi : i = 256*(i/256)+t.2.val) :
    ∃ s, Iteration H b t R s ∧ s.m < 2^32 ∧ ∀ e < 128, ∀ hu : κ bf16 (1/2^126) ℓ d (kept ℓ i) i h a ≤ 2^10,
      Stream (Values.column H.values H.shape R.query e hu) b.z s (Result f G b true (t.2.val%128) e) := by
  induction z : b.z generalizing b with
  | zero =>
    obtain ⟨s,A⟩ := H.iteration R hb hi
    obtain ⟨_,_,B⟩ := A.registers
    obtain ⟨old,prev,fac⟩ := B.start z
    refine ⟨s,A,A.width.2 (by rw [old]; decide),fun e he hu => ?_⟩
    have body := A.frame e he hu
    rw [z] at body
    exact .first body ⟨old,prev,fac,A.input.zero z e he⟩
  | succ k ih =>
    obtain ⟨u,_,g,ht,hz,hg⟩ := b
    dsimp only at z hz
    subst_vars
    let b : Block w := ⟨u,k,g,ht,by omega,hg⟩
    obtain ⟨r,A,width,earlier⟩ := ih (b:=b) R ⟨hb.home,hb.group⟩ rfl
    obtain ⟨s,B⟩ := H.iteration (b:=b.next hz) R hb hi
    refine ⟨s,B,B.width.2 (by rw [(A.link B).1]; exact width),fun e he hu => ?_⟩
    have body := B.frame e he hu
    obtain ⟨_,_,center,-⟩ := body.soft
    exact .next (earlier e he hu) body (A.link B) (fun _ hw => B.rescale center.width he hw)

#print axioms TileRun.stream
end Lachesis.FA4Clc.Proof
