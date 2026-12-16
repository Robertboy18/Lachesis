import Proofs.FA4.Stats.Touch
import Proofs.FA4Clc.Stats.Records
import Proofs.Kit.Matrix.Data

/-! # The rows identified by the actual scalar accesses -/

namespace Lachesis.FA4Clc.Proof.Stats

open Front Flow
open FA4 (Thread Point Profile four)
open FA4.Stats (Request)
open FA4.Protocol (At)

variable {ℓ : KLaunch} {d : KDecoded} {w : Work ℓ} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {tape : ∀ t, Tape ((ℓ.prog d).env t) (runs t)}
  {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {t t' : Thread ℓ} {p : Point} {r : StepOut Loc} {b b' : Cell w}
  {wr wr' : Bool} {e x : E} {l : Loc} {n m k : Nat}

def cells (w : Work ℓ) : FA4.Stats.Exchange ℓ (Cell w) :=
  ⟨fun _ c => c = w.home,Cell.point,Cell.phase,Cell.row,Cell.extra,Cell.bound⟩

theorem Execution.touch_own (H : Execution w f tape G) (hd : decodeKernelText text = .ok d)
    {y : Access Loc Empty .thread}
    (he : G.ev e = .own t (t,n) k (.acc y)) (hr : (runs t)[n]? = some r)
    (hb : (r.own[k]?).bind (·[m]?) = some (.acc y))
    (home : t.1 = w.home) (site : ((tape t).st n).pc ∈ sites) :
    (cells w).Touch f G e := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  rw [← H.input.matrix.matrix.pc home hi] at site
  obtain ⟨b,wr,hu,hp⟩ := H.place home hi site
  have hm := H.record hd hr hu hp
  cases wr <;> obtain ⟨u,rfl⟩ := hm <;> cases k <;> cases m <;> simp at hb
  all_goals subst y
  · exact ⟨t,b,false,hu,⟨_,_,hi,hp,he⟩,n,u,he⟩
  · exact ⟨t,b,true,hu,⟨_,_,hi,hp,he⟩,n,u,he⟩

theorem range (h : (cells w).Touch f G e) (hl : G.In e l) :
    ∃ n, 284 ≤ n ∧ n < 2332 ∧ l = FA4.shared w.home n := by
  obtain ⟨t,b,_,h⟩ := h
  obtain ⟨j,hj,he⟩ := h.byte.mp hl
  have := b.bounds
  exact ⟨b.addr+j,by omega,by omega,by rw [← (show t.1 = w.home from h.uses.1)]; exact he⟩

end Lachesis.FA4Clc.Proof.Stats
