import Proofs.FA4.Flow.Labels
import Proofs.FA4.SumStore

/-! # The LSE address and predicate at a checked store -/

namespace Lachesis.FA4.Cut

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

variable {ℓ : KLaunch} {d : KDecoded} {t : Thread ℓ}

variable {base pc : Nat} {s : Slice} {l : Log} {c : Call} {w : Bool} {table : Census} {v : State}

private theorem tail {n k : Nat} (h : s.stage n k = .tail) :
    s.o-1 < n ∧ s.o = s.o-1+1 ∧ s.j = k := by
  unfold Slice.stage at h
  split_ifs at h; omega

theorem lse_step (hd : Front.decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (hl : s.Expected (inspectAll table) ℓ d base t w l)
    (hm : (pc,some c) ∈ l) (hf : v.fault = false)
    (h : Seen ((ℓ.prog d).env t) v (some (c.eval (s.word ℓ base t.1))))
    (htag : c.tag = .store .global 4 1) :
    (∃ r v', Valid ((ℓ.prog d).env t) v r v') ∧ ∀ r v', Valid ((ℓ.prog d).env t) v r v' →
      SumStore ℓ d t (s.pos pc) r := by
  obtain ⟨x,y,hlegal,hcheck⟩ := hl
  have hpc : lse (s.frame (passes ℓ t.1) (keys ℓ) t.2 w) x y pc c :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp hcheck).2 _ hm
  simp only [lse,htag,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Slice.frame,
    List.any_eq_true,Bool.not_eq_true'] at hpc
  obtain ⟨⟨⟨hst,ht⟩,ht'⟩,k,hk,⟨hpc,hg⟩,ha⟩ := hpc
  replace ht := of_decide_eq_true ht
  replace ht' := of_decide_eq_true ht'
  obtain ⟨rfl,rfl⟩ := hlegal.2 hst ht ht'
  have htile : s.o-1 < passes ℓ t.1 ∧ s.o = s.o-1+1 ∧ s.j = keys ℓ := tail hst
  have hk' : k < 2 := by simp at hk; omega
  have hr : t.2.val%128 < 128 := by omega
  have hrow : 128*k+t.2.val%128 < 256 := by omega
  have hz : (skipRow k (t.2.val%128)).eval (s.word ℓ base t.1) = 0 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> simpa [Slice.guardRow] using hg
  obtain ⟨hvalid,haddr⟩ := (rows hc htile.1 hk' hr base s.j).2.2 hz
  simp only [Call.eval,htag,ha,List.map_cons,List.map_nil,Slice.word,haddr] at h
  have hx := (scalar_effects hd hc (t := t) hf).2.2 _ _ (hc.work_lt.mpr htile.1) hrow hvalid h
  refine ⟨hx.1,fun r v' hv => ⟨s.o-1,k,by omega,?_,hx.2 _ _ hv⟩⟩
  simp only [Slice.pos,Point.mk.injEq]
  exact ⟨htile.2.1,htile.2.2,hpc⟩

end Lachesis.FA4.Cut
