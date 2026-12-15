import Proofs.Kit.Warp.Ballot
import Proofs.Kit.Flow.Silent

/-!
# A lane with a true predicate cannot observe an empty ballot

The integer accumulation of bits fits the width of the ballot. The
executing lane's own offer belongs to the set it reads, by Prog.Met.
-/

namespace Lachesis.Warp

open Lachesis.Flow Lachesis.Front

private theorem bit_sum (n : Nat) (p : Fin n → Bool) :
    let m := ((List.finRange n).filter p).foldl (fun a k => a + 2^k.val) 0
    m < 2^n ∧ ∀ k, p k → 0 < m := by
  induction n with
  | zero =>
    exact ⟨by simp,fun k => Fin.elim0 k⟩
  | succ n ih =>
    have h := ih (p ∘ Fin.castSucc)
    dsimp only
    rw [List.finRange_succ_last,List.filter_append,List.filter_map,List.foldl_append,
      List.foldl_map,pow_succ]
    by_cases hk : p (Fin.last n) = true
    · simp only [List.filter_cons,hk,↓reduceIte,List.filter_nil,List.foldl_cons,List.foldl_nil,
        Fin.val_castSucc,Fin.val_last]
      exact ⟨by omega,fun _ _ => by have := Nat.two_pow_pos n; omega⟩
    · simp only [List.filter_cons,hk,Bool.false_eq_true,↓reduceIte,List.filter_nil,List.foldl_nil,
        Fin.val_castSucc]
      refine ⟨by omega,fun k h₀ => ?_⟩
      have hv : k.val < n := by
        by_contra! h'
        exact hk ((show k = Fin.last n from Fin.ext (by simp; omega)) ▸ h₀)
      exact h.2 ⟨k,hv⟩ h₀

theorem vote_true {Th Cta Clu : Type} {P : Prog Th Cta Clu Loc Reg}
    {runs : Th → List (StepOut Loc)} {t : Th} {i d : Nat} {r : StepOut Loc}
    {s s' : State} {a m : Src Reg} {o : Offer} {ins : Offers}
    (hm : P.Met runs) (hr : (runs t)[i]? = some r)
    (hc : (P.env t).code[s.pc]? = some (none,.vote .ballot d a false m))
    (hv : Valid (P.env t) s r s') (hs : s.val (P.env t) a = some 1)
    (he : MeetR r ((P.env t).meet s.meets) o ins) : votePred ins = 0 := by
  have ho : o.arg = 1 := by
    obtain ⟨mt,h⟩ := took hc rfl (stepFacts hv).1 hv
    simp only [Instr.step,hs,Option.bind_eq_bind,Option.bind_some] at h
    simp only [meetStep,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨_,_,_,_,_,_,h⟩ := h
    obtain ⟨st,hst,hmem⟩ := he.mem
    split at h <;> cases h <;> simp [syncEvs,meetEv] at hst <;>
      rcases hst with rfl|rfl <;> simp at hmem
    all_goals rw [hmem.1]
  obtain ⟨k,j,hj⟩ := he
  have own : ownAt runs t i k j = some (.meet ((P.env t).meet s.meets) o ins) :=
    by simpa [ownAt,hr] using hj
  have hoff := (hm t i k j _ _ _ own (P.env t).lane o).mpr ⟨t,i,k,j,ins,own,rfl⟩
  obtain ⟨hu,hp⟩ := bit_sum 32 (fun k => (ins k).any (·.arg != 0))
  have hn : 0 < voteOf .ballot ins := hp (P.env t).lane (by simp [hoff,ho])
  change voteOf .ballot ins < 2^32 at hu
  simp [votePred,AluOp.apply,Cmp.on,Cmp.test,Nat.mod_eq_of_lt hu,hn.ne',-Nat.reducePow]

#print axioms vote_true

end Lachesis.Warp
