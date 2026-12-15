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

structure Hit (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E)
    (t : Thread ℓ) (b : Cell w) (wr : Bool) (e : E) : Prop where
  uses : b.Uses t wr
  point : At f G t (b.point wr) 0 e
  event : ∃ j, if wr then ∃ u, G.ev e = .own t (t,j) 0 (.acc ⟨four t.1 b.addr,.write .weak u⟩)
      else ∃ u, G.ev e = .own t (t,j) 0 (.acc ⟨four t.1 b.addr,.read .weak .ret u⟩)

def Touch (w : Work ℓ) (f : Profile ℓ runs) (G : Exec (ids (Thread ℓ) Nat Nat Loc) E) (e : E) : Prop :=
  ∃ t, ∃ b : Cell w, ∃ wr, Hit f G t b wr e

theorem Execution.touch_own (H : Execution w f tape G) (hd : decodeKernelText text = .ok d)
    {y : Access Loc Empty .thread}
    (he : G.ev e = .own t (t,n) k (.acc y)) (hr : (runs t)[n]? = some r)
    (hb : (r.own[k]?).bind (·[m]?) = some (.acc y))
    (home : t.1 = w.home) (site : ((tape t).st n).pc ∈ sites) :
    Touch w f G e := by
  have hi := (List.getElem?_eq_some_iff.mp hr).1
  rw [← H.input.matrix.matrix.pc home hi] at site
  obtain ⟨b,wr,hu,hp⟩ := H.place home hi site
  have hm := H.record hd hr hu hp
  cases wr <;> obtain ⟨u,rfl⟩ := hm <;> cases k <;> cases m <;> simp at hb
  all_goals subst y
  · exact ⟨t,b,false,hu,⟨_,_,hi,hp,he⟩,n,u,he⟩
  · exact ⟨t,b,true,hu,⟨_,_,hi,hp,he⟩,n,u,he⟩

theorem Hit.writes (h : Hit f G t b wr e) :
    G.Writes e ↔ wr = true := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;> simp [Exec.Writes,Exec.acc?,he,Op.writes]

theorem Hit.read (h : Hit f G t b wr e) : G.Reads e ↔ wr = false := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;> simp [Exec.Reads,Exec.acc?,he,Op.reads]

theorem Hit.byte (h : Hit f G t b wr e) :
    G.In e l ↔ ∃ j < 4, l = FA4.shared t.1 (b.addr+j) := by
  cases wr <;> obtain ⟨_,_,he⟩ := h.event <;> simp [Exec.In,Exec.fp,he,Ev.fp,four,eq_comm]

theorem Hit.overlap (h : Hit f G t b wr e) (h' : Hit f G t' b' wr' x)
    (hl : G.In e l) (hl' : G.In x l) :
    t.1 = t'.1 ∧ b.row = b'.row ∧ b.extra = b'.extra := by
  obtain ⟨j,hj,he⟩ := h.byte.mp hl
  obtain ⟨j',hj',he'⟩ := h'.byte.mp hl'
  have hm := he.symm.trans he'
  simp only [FA4.shared,Loc.byte.injEq,Option.some.injEq,Prod.mk.injEq] at hm
  refine ⟨Fin.ext hm.2.1.1,?_⟩
  have := b.bound
  have := b'.bound
  simp only [Cell.addr,Cell.request,Request.addr] at hm
  cases h₀ : b.extra <;> cases h₁ : b'.extra <;> simp [h₀,h₁] at hm ⊢ <;> omega

theorem Touch.range (h : Touch w f G e) (hl : G.In e l) :
    ∃ n, 284 ≤ n ∧ n < 2332 ∧ l = FA4.shared w.home n := by
  obtain ⟨t,b,_,h⟩ := h
  obtain ⟨j,hj,he⟩ := h.byte.mp hl
  have := b.bounds
  exact ⟨b.addr+j,by omega,by omega,by rw [← h.uses.1]; exact he⟩

theorem Touch.writes_num (h : Touch w f G e) (hw : G.Writes e) : ∃ n, G.wv e = .num n := by
  obtain ⟨t,b,wr,h⟩ := h
  obtain rfl := h.writes.mp hw
  obtain ⟨_,u,he⟩ := h.event
  exact ⟨u,by simp [Exec.wv,Exec.acc?,he]⟩

theorem Touch.data (h : Touch w f G e) : G.Data e := by
  obtain ⟨t,b,wr,h⟩ := h
  cases wr <;> obtain ⟨_,_,he⟩ := h.event
  · exact .read he
  · exact .write he

theorem Touch.origin (H : Execution w f tape G) (h : Touch w f G e) (hl : G.In e l) :
    G.originCta e = G.home l := by
  obtain ⟨_,_,_,_,_,_,_,_,hh,_⟩ := H.input.matrix.events
  obtain ⟨t,b,wr,h⟩ := h
  obtain ⟨_,_,rfl⟩ := h.byte.mp hl
  obtain ⟨_,_,_,_,he⟩ := h.point
  simp only [Exec.originCta,he,hh]
  exact H.input.matrix.events.own_cta he

end Lachesis.FA4Clc.Proof.Stats
