import Proofs.FA4Clc.Output.Observe
import Proofs.FA4Clc.Output.Ship

/-!
# Every logical output in every complete execution

Start with the tile of the requested row and its actual owner. Follow
the owner's last key block to both observations at the end of the run.
-/

namespace Lachesis.FA4Clc.Proof

open Front
open FA4 (Thread lseAt)
open FA4.Out (CompleteExecution oBytes Values)
open Lachesis.Float (bf16)

variable {ℓ : KLaunch} {d : KDecoded} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- Even on a partial grid, the two estimates hold on every valid row
scheduled by an actual grid position, whoever runs its tile. -/
theorem tile_output (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : TileShape ℓ d) (hv : Values bf16 ℓ d)
    (run : CompleteExecution ℓ d G) (adm : G.Admitted)
    {p : Out.Point} (hp : Inside ℓ.grid p) {i e : Nat} (hi : i < FA4.seqQ ℓ)
    (row : Out.query ℓ p = i/256) (col : e < 128) :
    WithinAt ℓ d G i e (Out.head ℓ p) (Out.batch ℓ p) := by
  let h := Out.head ℓ p
  let a := Out.batch ℓ p
  have hh : h < heads ℓ := (hc.bounds hp).2.1
  have ha : a < batches ℓ := (hc.bounds hp).2.2.1
  obtain ⟨runs,hr,done,he⟩ := run
  obtain ⟨w,t,f,tape,R,H⟩ := observe hd hc hs hv hr he adm done hi hp row rfl rfl
  let b : Block w := ⟨t,w.extra t,i%256/128,Nat.lt_succ_of_le R.tile,by omega,by omega⟩
  obtain ⟨u,s,A⟩ := H.tail (b:=b) R rfl (Nat.add_comm ..)
  obtain ⟨n,P⟩ := Tail.path A
  obtain ⟨addr,os,hit,bytes⟩ := hs.toMapped.output hc.toForward col hi hh ha
  have allocated : (bytesAt ℓ (lseAt ℓ i h a) 4).isSome :=
    mapM_isSome fun j hj => (hc.lse i hi h hh a ha).2.1 j (List.mem_range.mp hj)
  obtain ⟨ls,lse⟩ := Option.isSome_iff_exists.mp allocated
  obtain ⟨o,ow,out,norm⟩ := P.ship A col hit bytes
  obtain ⟨l,lw,log,calcL⟩ := P.lse A lse
  have both : Final ℓ e s (Result f G b true (u.2.val%128) e) o l := ⟨norm,calcL⟩
  exact ⟨os,ls,by rw [oBytes,hit,Option.bind_some,bytes],lse,o,ow,l,lw,out,log,
    both.estimate hv hs hi (A.run e col)⟩

theorem output (hd : decodeKernelText text = .ok d)
    (hc : Contract ℓ d) (hs : Shape ℓ d) (hv : Values bf16 ℓ d)
    (E : Type) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (run : CompleteExecution ℓ d G) (adm : G.Admitted) : Within ℓ d G := by
  intro i hi e col h hh a ha
  obtain ⟨p,hp,r,rfl,rfl⟩ := hs.covers hc hi hh ha
  exact tile_output hd hc hs.toTileShape hv run adm hp hi r col

#print axioms tile_output
#print axioms output
end Lachesis.FA4Clc.Proof
