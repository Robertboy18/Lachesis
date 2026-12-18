import Proofs.FA4Clc.Steer.Answer
import Proofs.Kit.Barriers.Walk.Script
import Proofs.Kit.Warp.Shuffle
import Proofs.FA4Clc.Paths.Plan

/-!
# Lane observations on the whole path

The response projection has already established the meeting arguments
of each convergent warp. These give the broadcasts in each visit to the
matrix loop, including those carrying a shared memory descriptor.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Exec.Protocol Flow Flow.Barriers Flow.Barriers.Walk Front Mailbox

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Stream} {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}
  {p q : Program}

theorem replies (hd : decodeKernelText text = .ok d) (ha : ℓ.Admits d)
    (hr : (ℓ.prog d).Runs runs) (hx : (ℓ.prog d).ExecutesUpTo runs G) (adm : G.Admitted)
    (loads : LoadedPrefix G tape (fun t => (runs t).length))
    (M : Warp.Common (masks d) tape (fun t => (runs t).length))
    (ok : Prepared d g q)
    (path : Journey g G name tape (fun t => (runs t).length) h win v)
    (live : ((tape t).st (runs t).length).fault = false) :
    let w := Work.ofStream (ℓ := ℓ) t.1 (v t.1)
    let l := description.crew.memberAt (ℓ := ℓ) win t
    (w.entering 0 0 :: w.route).IsChain
      (refinement.Answers p l (tape t) (runs t).length) := by
  intro w l
  obtain ⟨_,_,el,R,hist,_⟩ := path
  have len : untilLive (tape t) (runs t).length = (runs t).length := by simp [untilLive,live]
  obtain ⟨cover,_⟩ := Bool.and_eq_true_iff.mp (FA4.of_decode checkedMasks hd)
  refine w.travels.1.1.imp ?_
  intro a b edge
  obtain ⟨k,j,z,i,rfl⟩ := edge.cut
  rw [← len]
  refine Walk.answers h ha ok.slots ok.names ok.clean ok.pairs hr hx adm loads le_rfl
    ?_ R (hist t.1) (fun n => if n < 4 then xyz (pos ℓ.grid t.1) n else w.value j i n)
    rfl rfl (inputsAt w k j z i b)
  intro n s guard instr hn hf line _ _ on
  apply known_reply el (h.entry win t).1 (h.addressed win t).rank hn hf line on
  rintro dst pred a mask rfl
  have recAt := List.getElem?_eq_getElem hn
  obtain ⟨mt,step⟩ := took line on ((tape t).fault_free hn) ((tape t).step recAt)
  simp only [bits, Nat.pow_zero, Nat.div_one]
  refine Warp.shuffle_of_agreement hr ?_ recAt step hf
  intro u k j i' k' j' l x y ins ins' me him site
  exact (M.same hr cover noMask me him (Warp.visit me).length (Warp.visit him).length).2
    (by simp [Warp.Checked,Warp.checkedI,site,line]) (by simp [site,line])

end Lachesis.FA4Clc.Proof.Paths
