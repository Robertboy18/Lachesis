import Proofs.FA4Clc.Write.Protected

/-! # The visits behind a thread store and a tensor transfer -/

namespace Lachesis.FA4Clc.Proof.Out

open Front Flow Flow.Barriers Exec.Protocol
open FA4 (Thread)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {win : Nat → Nat → Fin 32} {v : Fin ℓ.nctas → Mailbox.Stream}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {name : E → Name (Thread ℓ) Loc} {g : Schedule Cut LocalWord Nat}
  {e : E} {l : Loc} {t : Thread ℓ} {n k j : Nat} {x : StepOut Loc}

theorem issued {i : Instr Nat} {guard : Guard Nat}
    (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (checked : Checked d g)
    (tr : Trace G tape win v)
    (hit : (runs t)[n]? = some x)
    (line : d.body[((tape t).st n).pc]? = some (guard,i))
    (active : guard.eval ((ℓ.prog d).env t) ((tape t).st n) = some true)
    (look : (sources i).isSome) :
    ∃ p, Visit tape win v t n p ((tape t).st n).pc ∧
      Sent ℓ d t (choice (ℓ := ℓ) win t) p ((tape t).st n).pc x := by
  have lt := (List.getElem?_eq_some_iff.mp hit).1
  have step := (tape t).step hit
  obtain ⟨turn,_,sent⟩ := port hd hc hc.admits hc.smem (hc.maps 8 (by decide)) checked tr
    lt.le step.fault line active look
  exact ⟨_,⟨lt,⟨_,_,line,active,look⟩,rfl,turn,rfl⟩,sent _ _ (Flow.took line active step.fault step)⟩

theorem own {a : Access Loc Empty .thread} {p : Point}
    (visit : Visit tape win v t n p ((tape t).st n).pc)
    (sent : Sent ℓ d t (choice (ℓ := ℓ) win t) p ((tape t).st n).pc x)
    (ev : G.ev e = .own t (t,n) k (.acc a)) (named : name e = .own t n k j)
    (slot : (x.own[k]?).bind (·[j]?) = some (.acc a)) (hit : G.In e l) :
    Store G name tape win v l e := by
  cases sent with
  | scalar g hg lane site valid rec =>
    obtain ⟨ls,y,rfl,atL⟩ := rec
    cases k <;> cases j <;> simp at slot
    subst a
    simp only [Exec.In,Exec.fp,ev,Ev.fp] at hit
    rw [site] at visit
    refine ⟨named.symm ▸ Writer.scalar visit hg lane valid (atL _ hit),?_,?_⟩
    · simp [Exec.Reads,Exec.acc?,ev,Op.reads]
    simp [Exec.obj,Exec.IsMbarInit,Exec.acc?,ev,Op.mapR,Op.obj]
  | tensor _ _ _ _ _ _ rec =>
    obtain ⟨_,_,_,_,_,_,_,rfl,_⟩ := rec
    cases k <;> cases j <;> simp at slot

end Lachesis.FA4Clc.Proof.Out
