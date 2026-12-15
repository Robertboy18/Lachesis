import Proofs.FA4.Output.Invariants
import Proofs.FA4.Output.Epilogue
import Proofs.FA4.Output.Statistics
import Proofs.FA4.Output.Log
import Proofs.FA4.Output.Normalize
import Proofs.FA4.Output.Ship
import Proofs.FA4.Output.Ends
import Proofs.FA4.Output.Realize

/-!
# From the executed row to the final words

Select the last visit on the tape provided by invariants. Its sum
and saved reference reach the same correction lane. Follow the output
words to coherence-last writes before applying any size hypothesis.
-/

namespace Lachesis.FA4.Out.Proof

open Lachesis.Front
open Lachesis.Float (f16 f32)
open Lachesis.FA4.Matrix (Block)

variable {d : KDecoded} {ℓ : KLaunch}

private theorem each {ι : Sort*} {B : Prop} {p q : ι → Prop}
    (h : ∀ i, p i ∧ (B → q i)) :
    (∀ i, p i) ∧ (B → ∀ i, q i) :=
  ⟨fun i => (h i).1, fun hb i => (h i).2 hb⟩

/-- The LSE store needs the signed count premise; the O store needs none. -/
theorem bounds (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (hv : TileInputs ℓ d)
    {runs : Thread ℓ → List (StepOut Loc)}
    (hrun : (ℓ.prog d).Runs runs) (hcomp : (ℓ.prog d).Complete runs)
    {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
    (hex : (ℓ.prog d).Executes runs G) (had : G.Admitted) :
    OBound ℓ d G ∧ (seqQ ℓ < 2^31 → LBound ℓ d G) := by
  obtain ⟨f,H,rows⟩ := invariants hd hc hv hrun hcomp hex had
  unfold OBound LBound
  refine each fun tile => each fun ht => each fun r => each fun hr => ?_
  obtain ⟨t,x,_,p,hp,hrw,page,hpass,hg,s,inv⟩ := rows tile ht r hr
  let z : Fin (keys ℓ) := ⟨keys ℓ-1,by have := hv.counts.1; omega⟩
  let b : Block ℓ t.1 := ⟨p,z,r/128,hpass,z.isLt,hg⟩
  have last : Invariant b f G x (s z) := inv z
  have hz : b.z+1 = keys ℓ := Nat.sub_add_cancel hv.counts.1
  have hw : work ℓ t.1 b.tile = tile := hp
  have hi : 256*query ℓ tile + 128*b.g + t.2.val%128 = 256*query ℓ tile+r := by
    dsimp only [b]; omega
  obtain ⟨u,y,_,ht',hru,page',i,j,d₁,d₂,a₁,a₂,hi₁,hp₁,hl₁,hs,hi₂,hp₂,hl₂,hm⟩ :=
    last.statistics H hv page hz
  constructor
  · intro e he a ls ha hls
    obtain ⟨v,n,hwrite,hv',-,norm⟩ := H.normalize ht' hz page' hi₁ hp₁ hl₁ hs he
    obtain ⟨w,m,hinit,hwr,hval,parts⟩ := H.ship (b := b) hv.toTileShape ht' he
      hwrite hv' (by rw [hw,hru,hi]; exact ha) hls
    have small : bits n (16*(e%2)) 16 < 2^16 := Nat.mod_lt _ (Nat.two_pow_pos _)
    obtain ⟨hend,unique⟩ := H.half hls hinit hwr hval small parts
    refine ⟨⟨_,small,hend,unique⟩,?_⟩
    intro v' _ he' κ hu hκ
    rw [unique v' he']
    have result (M : ℝ) (hM : ∀ j < seqK ℓ, |inV ℓ d j e (head ℓ tile) (batch ℓ tile)| ≤ M) :
        let v := bits n (16*(e%2)) 16
        (f16.ex false v).fin = true ∧
          |val f16 v-attnO ℓ d (256*query ℓ tile+r) e (head ℓ tile) (batch ℓ tile)| ≤
            errorO (keys ℓ) κ (meanAbsV ℓ d (256*query ℓ tile+r) e (head ℓ tile) (batch ℓ tile)) M := by
      obtain ⟨hf,hl,-,w,hw',ho⟩ := last.estimate H hv page hw hi hz he hu hκ hM
      rw [← hru] at hw'
      obtain ⟨_,_,_,ha,hb,hc⟩ := norm w hw' hf hl
      exact ho ha hb hc
    exact ⟨(result (2^15) (fun _ _ => hv.magnitude _)).1,fun M hM => (result M hM).2⟩
  · intro hq ls hrow hbytes
    obtain ⟨z',hz',ends,g,y,w,hg,hy,hmul,select⟩ :=
      H.log_store ht' hz page' hi₁ hp₁ hl₁ hs hi₂ hp₂ hl₂ hm hq
        (by rw [hw,hru,← Nat.add_assoc,hi]; exact hrow)
        (ls := ls) (by rw [hw,hru,← Nat.add_assoc,hi]; exact hbytes)
    refine ⟨⟨_,hz',(ends _).mpr rfl,fun v => (ends v).mp⟩,?_⟩
    intro v _ hv' κ hu hκ
    rw [(ends v).mp hv']
    obtain ⟨hf,hl,hL,-⟩ := last.estimate H hv page hw hi hz
      (by decide : 0 < 128) hu hκ (M := 2^15) (fun _ _ => hv.magnitude _)
    rw [select,Normalize.test hf hl,ite_eq_right (by decide)]
    exact hL hg hy hmul

theorem output (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hv : TileInputs ℓ d) (hq : seqQ ℓ < 2^31) :
    Out.output hd hc hv := by
  intro runs hr complete E G hex had
  obtain ⟨ho,hl⟩ := bounds hd hc hv hr complete hex had
  exact ⟨ho,hl hq⟩

theorem claim (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) :
    Out.claim hd hc :=
  ⟨safe hd hc,realizable hd hc,output hd hc⟩

#print axioms bounds
#print axioms output
#print axioms realizable
#print axioms claim

end Lachesis.FA4.Out.Proof
