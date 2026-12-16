import Proofs.FA4.Output.Correction.Graph
import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Round.Compare

/-!
# The choice to rescale

The comparison consumes the exchanged factor. If it is below one,
the executing lane alone suffices for a nonempty ballot. If it equals
one either branch is possible, depending on the warp's other lanes.
-/

namespace Lachesis.FA4.Out.Rescale

open Lachesis.Front Lachesis.Flow Lachesis.Warp
open Lachesis.Float (f32 f32_cmp f32_one f32_unit)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {f : Profile ℓ runs} {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {g i j dst p a : Nat} {u : Thread ℓ} {x : ThreadTape d runs u} {addr : Src Reg}

private theorem one (hw : a < 2^32) (hf : (f32.ex false a).fin = true)
    (h : val f32 a = 1) : a = 0x3f800000 := by
  unfold val at h
  obtain ⟨m,-,-,he,hm⟩ := f32_unit hw hf (by linarith) (by linarith)
  have hw' : m = 2^23 := by exact_mod_cast (show (m:ℝ) = 2^23 by linarith)
  omega

private theorem under {e : Env Reg Loc} {s s' : State} {r : StepOut Loc}
    (hc : e.code[s.pc]? = some (none,.alu below p [.reg dst,.imm 0x3f800000]))
    (hv : Valid e s r s') (hs : s.regs dst = some a)
    (hf : (f32.ex false a).fin = true) (h : val f32 a < 1) : s'.regs p = some 1 := by
  obtain ⟨n,ht⟩ := took hc rfl (stepFacts hv).1 hv
  simp [Instr.step,TState.val,hs,Option.bind_eq_some_iff,Option.guard_eq_some'] at ht
  obtain ⟨hg,_,rfl⟩ := ht
  have hn : n = below.apply [a,0x3f800000] := Origin.determined rfl hg.2
  have hh : ((f32.ex false a).toRat : ℝ) < ((f32.ex false 0x3f800000).toRat : ℝ) :=
    h.trans_eq f32_one.symm
  rw [below,AluOp.apply,f32_cmp hf rfl,compare_lt_iff_lt.mpr hh] at hn
  simp [TState.adv,hn,Float.Rel.holds]

theorem branch {s : Layout} (run : (ℓ.prog d).Runs runs) (hc : check d s)
    (he : Exited ((ℓ.prog d).env u) (x.st (runs u).length))
    (hi : i < j) (hj : j < (runs u).length)
    (ha : (x.st i).pc = s.start) (hb : (x.st j).pc = s.target + 1)
    (hl : d.body[s.start]? = some (none,.ld .weak (.sp .shared) 4 [dst] addr))
    (hs : (x.st (i+1)).regs dst = some a)
    (hw : a < 2^32) (hf : (f32.ex false a).fin = true) (hu : val f32 a ≤ 1) :
    i+(s.vote+3) ≤ j ∧ (∀ k < s.vote+3, (x.st (i+k)).pc = s.start + k) ∧
    (a = 0x3f800000 ∧ (x.st (i+(s.vote+3))).pc = s.target ∨
      (x.st (i+(s.vote+3))).pc = s.start + (s.vote+3) ∧
      Tape.straight d.body (s.start+(s.vote+3)) (s.width-(s.vote+3))) := by
  obtain ⟨hlen,wide,hstart,hvote,htail,hkeep,p,out,m,hpred,hcode⟩ := decision hc hl
  obtain ⟨hle,hpc,-⟩ := x.span hstart hi hj ha
    (fun k hk => by rw [hb]; unfold Layout.target; omega)
  have hx : i+s.vote < (runs u).length := lt_of_le_of_lt hle hj
  have h₂ := hpc _ le_rfl
  obtain ⟨_,h₃,h₄,r,o,ins,hr,hm,h₅⟩ := ballot_next x hvote hx h₂
    (fun _ _ _ _ => .inr he)
  simp only [Nat.add_assoc] at h₃ h₄ h₅
  have hp (k : Nat) (hk : k < s.vote+3) : (x.st (i+k)).pc = s.start + k := by
    rcases le_or_gt k s.vote with h|h
    · exact hpc k h
    rcases (show k = s.vote+1 ∨ k = s.vote+2 by omega) with rfl | rfl
    · exact h₃
    · exact h₄
  have hs' : i+(s.vote+3) ≤ j := by
    by_contra! h
    have h' := hp (j-i) (by omega)
    rw [Nat.add_sub_of_le hi.le,hb] at h'
    unfold Layout.target at h'
    omega
  refine ⟨hs',hp,?_⟩
  split at h₅
  · exact .inr ⟨h₅,htail⟩
  next hzero =>
    refine .inl ⟨?_,h₅⟩
    apply one hw hf
    refine hu.eq_or_lt.resolve_right ?_
    intro h
    have saved : (x.st (i+(s.vote-1))).regs dst = some a := by
      refine Eq.trans (x.keeps hkeep (by omega : i+1 ≤ i+(s.vote-1)) (by omega) ?_ dst
        (by simp)) hs
      intro k hk hk'
      have atK := hp (k-i) (by omega)
      rw [Nat.add_sub_of_le (by omega : i ≤ k)] at atK
      omega
    have ht : (x.st (i+s.vote)).regs p = some 1 := by
      have hv := x.step (List.getElem?_eq_getElem
        (show i+(s.vote-1) < (runs u).length by omega))
      rw [show i+s.vote = i+(s.vote-1)+1 by omega]
      exact under (p := p) (by rw [hp _ (by omega)]; exact hpred) hv saved hf h
    exact hzero (vote_true (d := out) (m := m) (a := .reg p) run.2.1 hr
      (by rw [h₂]; exact hcode) (x.step hr) ht hm)

#print axioms branch
end Lachesis.FA4.Out.Rescale
