import Proofs.FA4.Stats.Trace
import Proofs.FA4.Flow.Scalar

/-! # Extract statistics events at the checked scalar instructions -/

namespace Lachesis.FA4.Stats

open Lachesis.Front Lachesis.Flow
open Cut (Slice Frame View)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {t : Thread ℓ} {s : Slice} {a : Cut.Frame} {q : Request} {b : Cell ℓ}
  {pc base : Nat} {wr w : Bool} {l : Log} {c : Call} {v v' : State} {r : StepOut Loc}

private theorem need (hi : inspect a l) (hq : q ∈ requests a) :
    (∃ c, (q.pc (a.stage == .tail),c) ∈ l) ∧
    ∀ {c}, (q.pc (a.stage == .tail),c) ∈ l → c = some q.call := by
  obtain ⟨hh,h⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hi).1 _ hq)
  obtain ⟨⟨pc,c⟩,hm,hpc⟩ := List.any_eq_true.mp hh
  have he : pc = q.pc (a.stage == .tail) := beq_iff_eq.mp hpc
  subst pc
  exact ⟨⟨_,hm⟩,fun hc => by simpa using List.all_eq_true.mp h _ hc⟩

private theorem from_check (hi : inspect a l) (hm : (pc,some c) ∈ l) (htag : handles pc c.tag) :
    ∃ q ∈ requests a, pc = q.pc (a.stage == .tail) ∧ c = q.call := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hi).2 _ hm
  simp only [Option.any_some,htag,Bool.not_true,Bool.false_or,List.any_eq_true,beq_iff_eq] at h
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q,hq,rfl,Option.some.inj ((need hi hq).2 hm)⟩

private theorem from_call {ρ : Valuation} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hf : v.fault = false)
    (hseen : Seen ((ℓ.prog d).env t) v (some ((b.request wr).call.eval ρ))) :
    (∃ r v', Valid ((ℓ.prog d).env t) v r v') ∧ ∀ r v', Valid ((ℓ.prog d).env t) v r v' →
      (b.request wr).record t.1 r := by
  obtain ⟨hread,hwrite,_⟩ := scalar_effects (t := t) hd hc hf
  obtain ⟨ha,_,hb⟩ := b.bounds
  cases wr
  · obtain ⟨he,hr⟩ := hread b.addr ha (by omega) hseen
    refine ⟨he,fun r v' hv => ?_⟩
    obtain ⟨u,_,hu,_⟩ := hr _ _ hv
    exact ⟨u,hu⟩
  · exact hwrite b.addr ha (by omega) hseen

theorem step (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hs : s.Valid (passes ℓ t.1) (keys ℓ) t.2)
    (hi : inspect (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) l) (hm : (pc,some c) ∈ l)
    (hf : v.fault = false) (hseen : Seen ((ℓ.prog d).env t) v (some (c.eval (s.word ℓ base t.1))))
    (htag : handles pc c.tag) :
    (∃ r v', Valid ((ℓ.prog d).env t) v r v') ∧ ∀ r v', Valid ((ℓ.prog d).env t) v r v' →
      Records ℓ t (s.pos pc) r := by
  obtain ⟨q,hq,rfl,rfl⟩ := from_check hi hm htag
  obtain ⟨b,wr,hu,rfl,rfl⟩ := of_frame (t := t) hs hq
  obtain ⟨he,hr⟩ := from_call hd hc hf hseen
  exact ⟨he,fun r v' hv => ⟨b,wr,hu,by rw [(hu.at_frame w).2]; rfl,hr r v' hv⟩⟩

theorem trace (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d) (view : View inspect d f) :
    Trace d f := by
  constructor
  · intro t b wr hu
    obtain ⟨l,hi,hl⟩ := view.visit t _ hu.slice
    obtain ⟨hm,he⟩ := hu.at_frame (f.wins t)
    obtain ⟨c,hm⟩ := (need hi hm).1
    rw [he] at hm
    exact hl _ hm
  · intro t b wr n r hn hu hp
    obtain ⟨s,l,pc,c,base,v,v',_,hi,_,hm,hp',_,hf,hseen,hv,_⟩ := view.step hn
    have he := hp'.symm.trans hp
    rcases s with ⟨o,j⟩
    obtain ⟨rfl,rfl,rfl⟩ := Point.mk.inj he
    obtain ⟨hq,ht⟩ := hu.at_frame (f.wins t)
    have h := (need hi hq).2 (c := c)
    rw [ht] at h
    cases h hm
    exact (from_call hd hc hf hseen).2 _ _ hv

end Lachesis.FA4.Stats
