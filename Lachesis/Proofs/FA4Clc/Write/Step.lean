import Proofs.FA4Clc.Write.Ports
import Proofs.FA4Clc.Steer.Local

/-!
# One classification for the executed and pending outputs

The continuation theorem must also cover final states which were not
chosen by the preferred tapes in the safety argument. Rebuild the
account on a tape ending in the particular requested state.
-/

namespace Lachesis.FA4Clc.Proof.Out
open Flow Flow.Barriers Flow.Barriers.Walk Mailbox Front Exec.Protocol
variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat} {p : Program}
  {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E}
  {name : E → Name (Fin ℓ.nctas × Fin ℓ.nthreads) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Stream}
  {index : (Fin ℓ.nctas × Fin ℓ.nthreads) → (Fin ℓ.nctas × Fin ℓ.nthreads) × Nat → Nat}

variable {i : Instr Nat} {guard : Guard Nat} {n : Nat}
  (hd : decodeKernelText text = .ok d) (H : Contract ℓ d) (ha : ℓ.Admits d)
  (smem : 232448 ≤ ℓ.dyn) (maps : ∃ m ∈ FA4.mapAt ℓ d 8, FA4.Tile m)
  (checked : Checked d g) (tr : Trace G tape win v)

include hd H ha smem maps checked tr

theorem port (le : n ≤ (runs t).length) (live : ((tape t).st n).fault = false)
    (site : d.body[((tape t).st n).pc]? = some (guard,i))
    (on : guard.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (look : (sources i).isSome) :
    let m := stepAt tape win t n
    let s := (tape t).st n
    let e := (ℓ.prog d).env t
    m ≤ (v t.1).extra ∧ Can e s i ∧ ∀ r u, Took e s i r u →
      Sent ℓ d t (choice (ℓ := ℓ) win t) (point (ℓ := ℓ) v t m) s.pc r := by
  obtain ⟨inputs,q⟩ := Option.isSome_iff_exists.mp look
  obtain ⟨zs,ts,zero,get,ok,_⟩ := tr.atStep t n le live site on q
  have yes := eligible (Bool.and_eq_true_iff.mp ok).1
  have hp := tr.inside _ _ yes
  obtain ⟨certP,cert⟩ := certificate hd
  obtain ⟨mem,heap⟩ := storage_eq hd smem
  refine ⟨yes,?_⟩
  unfold sources at q
  split at q
  · rename_i a src
    cases q
    refine scalar ha H heap hp zero get ok ?_
    have pass := FA4.of_decode defined hd
    simp only [Operands.allowed,Operands.tested,Bool.and_eq_true,Option.any_eq_true] at pass
    obtain ⟨⟨sites,_,test⟩,_⟩ := pass
    have actual := (Operands.atEnd checked.ready test ((tape t).prior le) live site).2
    obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp actual
    obtain ⟨_,_,_,hsrc,_⟩ := Warp.mapM_two (a := a) (b := src) eq
    exact Option.isSome_iff_exists.mpr ⟨_,hsrc⟩
  · cases q
    exact tensor ha H heap hp mem cert maps get ok
  cases q

omit tr maps in
theorem progress (one : ℓ.block = (512,1,1)) (walk : steering d g)
    (boxes : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
    (hr : (ℓ.prog d).Runs runs) (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (clean : ∀ {t s}, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s → s.fault = false)
    {s : State} (run : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s) :
    Operands.Needed remaining d ℓ t s := by
  classical
  choose traces _ using fun u => of_run (hr.1 u).choose_spec
  obtain ⟨x,rfl⟩ := of_run run
  let T := Function.update traces t x
  have eq : T t = x := Function.update_self ..
  obtain ⟨name,inj,_,hn,_⟩ := he.upTo
  have A := admitted hd one boxes ha hr T he checked walk adm inj hn
  obtain ⟨_,cert⟩ := certificate hd
  obtain ⟨_,win,v,path⟩ := A.plan
  have tr := trace hd ha one H cert checked hr he adm (fun u => clean (T u).last_run) path
  rw [←eq]
  intro guard i site on left _ _
  exact (port hd H ha smem (boxes 8 (by simp)) checked tr
    le_rfl (clean (T t).last_run) site on (cert.left site left)).2.1

#print axioms port
#print axioms progress
end Lachesis.FA4Clc.Proof.Out
