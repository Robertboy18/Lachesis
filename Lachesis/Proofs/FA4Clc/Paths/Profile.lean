import Proofs.FA4Clc.Paths.Jumps
import Proofs.FA4Clc.Paths.Script
import Proofs.FA4Clc.Paths.Checked
import Proofs.FA4Clc.Paths.Replies
import Proofs.FA4Clc.Routing.Delivery

/-!
# One profile for the control and data instructions

Each CTA uses its actual stream of cancellation replies. Every lane
keeps its warp's elected member. The same position map covers shared
memory, Tensor Memory and the barrier handoffs between them.
-/

namespace Lachesis.FA4Clc.Proof.Paths

open Exec.Protocol Flow Flow.Barriers Flow.Barriers.Walk Front Mailbox
open FA4 (Profile Thread)

variable {ℓ : KLaunch} {d : KDecoded} {g : Schedule Cut LocalWord Nat}
  {runs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {name : E → Name (Thread ℓ) Loc}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {t : Thread ℓ} {win : Nat → Nat → Fin 32}
  {v : Fin ℓ.nctas → Stream} {h : Blocks description d ℓ "__dynamic_shmem__0" .exit}

private theorem unique (block : ℓ.block = (512,1,1)) (win : Nat → Nat → Fin 32) (t : Thread ℓ) :
    ∃! u : Thread ℓ, u.1 = t.1 ∧ u.2.val/32 = t.2.val/32 ∧
      Routing.elected (Blocks.wins (ℓ := ℓ) win u.1) u.2 := by
  have total : ℓ.nthreads = 512 := by simp [KLaunch.nthreads,block,PTX.vol]
  have lt := t.2.isLt
  have winner := (win t.1 (t.2.val/32)).isLt
  let i := 32*(t.2.val/32)+(win t.1 (t.2.val/32)).val
  have same : i/32 = t.2.val/32 := by unfold i; omega
  have mod : i%32 = (win t.1 (t.2.val/32)).val := by unfold i; omega
  refine ⟨(t.1,⟨i,by unfold i; omega⟩),⟨rfl,same,?_⟩,?_⟩
  · simp [Routing.elected,Blocks.wins,same,mod]
  rintro u ⟨cta,warp,yes⟩
  simp only [Routing.elected,Blocks.wins,beq_iff_eq,cta,warp] at yes
  exact Prod.ext cta (Fin.ext (show u.2.val = i by unfold i; omega))

structure ProfileOf (tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t))
    (win : Nat → Nat → Fin 32) (v : Fin ℓ.nctas → Stream)
    (f : Profile ℓ runs) : Prop where
  wins : ∀ t, f.wins t = Routing.elected (Blocks.wins (ℓ := ℓ) win t.1) t.2
  read : ∀ t, Readout recorder (tape t)
    (book (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t))
  pos : ∀ t, f.pos t = place recorder (tape t)
    (book (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (f.wins t))
  prefer : ∀ t, (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
      Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)

theorem profile (hd : decodeKernelText text = .ok d) (block : ℓ.block = (512,1,1))
    (ha : ℓ.Admits d) (hr : (ℓ.prog d).Runs runs)
    (he : (ℓ.prog d).Executes runs G) (adm : G.Admitted)
    (A : Account g G name tape (fun t => (runs t).length))
    (path : Journey g G name tape (fun t => (runs t).length) h win v)
    (steer : steering d g)
    (live : ∀ t, ((tape t).st (runs t).length).fault = false)
    (prefer : ∀ t, (∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t) s ∧
      Exited ((ℓ.prog d).env t) s) → Exited ((ℓ.prog d).env t) ((tape t).st (runs t).length)) :
    ∃ f : Profile ℓ runs, ProfileOf tape win v f := by
  obtain ⟨q,ok⟩ := prepared steer
  obtain ⟨p,code,good,passed⟩ := closed hd
  have M := peers hd h.aligned ha hr he.upTo adm A.facts A.loads (fun _ => le_rfl)
  let wins := fun t : Thread ℓ => Routing.elected (Blocks.wins (ℓ := ℓ) win t.1) t.2
  let data := fun t : Thread ℓ => book (Work.ofStream (ℓ := ℓ) t.1 (v t.1)) t.2 (wins t)
  have result (t : Thread ℓ) : Readout recorder (tape t) (data t) := by
    have lt : t.2.val < 512 := by simpa [KLaunch.nthreads,block,PTX.vol] using t.2.isLt
    let w := Work.ofStream (ℓ := ℓ) t.1 (v t.1)
    let l := description.crew.memberAt (ℓ := ℓ) win t
    have eq : l = lane (wins t) t.2 routes := by
      change lane (wins t) (32*(t.2.val/32)+t.2.val%32) routes = _
      rw [Nat.div_add_mod]
    have pass : refinement.check (recorder.edge refinement l (need t.2 (wins t)) p)
        1024 root (entry t.2) := by rw [eq]; exact passed t.2 lt _
    obtain ⟨_,_,window,_,_,start,last⟩ := h.entry win t
    have fin : l.last (refinement.project (w.route.getLastD (w.entering 0 0))) := by
      rw [w.travels.1.2]
      exact last
    have valid := w.travels.1.1.imp (fun _ _ e => e.legal)
    have resp := replies (p := p) hd ha hr he.upTo adm A.loads M ok path (live t)
    have view := Recorder.traverse (w := recorder) (r := refinement) (l := l) (x := tape t) (a := w.entering 0 0) (as := w.route)
      code good window ⟨le_rfl,live t⟩ (ok.start block t _ rfl) rfl start pass valid resp fin
    rw [itinerary] at view
    exact ⟨by rw [(tape t).start]; exact first hd, jumps hd (tape t),
      fun _ mem => marked lt mem,order w _ lt,view.1,view.2⟩
  exact ⟨⟨fun t => place recorder (tape t) (data t),wins,unique block win,
    fun {t _ _} hj hi => (result t).mono hj hi⟩,fun _ => rfl,result,fun _ => rfl,prefer⟩

end Lachesis.FA4Clc.Proof.Paths
