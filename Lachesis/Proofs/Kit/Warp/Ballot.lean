import Proofs.Kit.Warp.Visits
import Proofs.Kit.Flow.Tape

/-! # A ballot followed by a branch testing its result

The successor of the branch is determined entirely by the meeting instance.
Only the path, not the value of any predicate fed into the vote, is needed.
-/

namespace Lachesis.Warp

open Lachesis.Front Lachesis.Flow

def ballotJump (code : List (Guard Reg × Instr Reg)) (v dest : Nat) : Bool :=
  match code[v]?, code[v+1]?, code[v+2]? with
  | some (none,.vote .ballot d _ _ _), some (none,.alu (.setp .eq 32 false) p [.reg d',.imm 0]),
      some (some (p',true),.bra y) =>
    d == d' && p == p' && y == dest && code[v+3]?.isSome && code[dest]?.isSome
  | _, _, _ => false

def votePred (ins : Offers) : Nat := (AluOp.setp .eq 32 false).apply [voteOf .ballot ins,0]

private theorem ballotCode {code : List (Guard Reg × Instr Reg)} {v dest : Nat}
    (h : ballotJump code v dest) :
    ∃ d p a b m, code[v]? = some (none,.vote .ballot d a b m) ∧
      code[v+1]? = some (none,.alu (.setp .eq 32 false) p [.reg d,.imm 0]) ∧
      code[v+2]? = some (some (p,true),.bra dest) ∧ code[v+3]?.isSome ∧ code[dest]?.isSome := by
  unfold ballotJump at h
  split at h
  · simp only [Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,h1⟩,h2⟩ := h
    exact ⟨_,_,_,_,_,by assumption,by assumption,by assumption,h1,h2⟩
  · contradiction

variable {e : Env Reg Loc} {s s' : State} {r : StepOut Loc} {d p v dest : Nat}

theorem ballot_meets {code : List (Guard Reg × Instr Reg)} (h : ballotJump code v dest) :
    (code[v]?).any (fun x => x.2.mask.isSome) := by
  obtain ⟨_,_,_,_,_,hc,_⟩ := ballotCode h
  rw [hc]; rfl

private theorem ballotStep {a b m}
    (hc : e.code[s.pc]? = some (none,.vote .ballot d a b m))
    (hv : Valid e s r s') :
    s'.pc = s.pc ∨ s'.pc = s.pc+1 ∧
      ∃ o ins, MeetR r (e.meet s.meets) o ins ∧ s'.regs d = some (voteOf .ballot ins) := by
  obtain ⟨mt,h⟩ := took hc rfl (stepFacts hv).1 hv
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_,_,h⟩ := h
  simp only [meetStep, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_,_,_,_,_,_,h⟩ := h
  split at h <;> cases h
  · exact .inr ⟨rfl,_,mt.1,⟨0,0,rfl⟩,by simp [TState.adv]⟩
  · exact .inl rfl

private theorem predicateStep {ins : Offers}
    (hc : e.code[s.pc]? = some (none,.alu (.setp .eq 32 false) p [.reg d,.imm 0]))
    (hv : Valid e s r s') (hreg : s.regs d = some (voteOf .ballot ins)) :
    s'.pc = s.pc+1 ∧ s'.regs p = some (votePred ins) := by
  have hf := (stepFacts hv).1
  unfold Valid at hv
  rw [hc] at hv
  obtain ⟨n,h⟩ := hv
  change Nat at n
  simp [step,hf,Guard.eval,Instr.step,TState.val,hreg,Option.guard_eq_some',Option.bind_eq_some_iff] at h
  obtain ⟨hg,_,rfl⟩ := h
  have he : n = votePred ins := eq_of_beq (show (n == votePred ins) = true from hg.2)
  subst n
  exact ⟨rfl,by simp [TState.adv]⟩

private theorem branchStep {n : Nat}
    (hc : e.code[s.pc]? = some (some (p,true),.bra dest))
    (hv : Valid e s r s') (hreg : s.regs p = some n) :
    s'.pc = if n = 0 then s.pc+1 else dest := by
  have hf := (stepFacts hv).1
  unfold Valid at hv
  rw [hc] at hv
  obtain ⟨⟨⟩,h⟩ := hv
  by_cases hn : n = 0 <;>
    simp [step,hf,Guard.eval,Instr.step,TState.val,hreg,hn,guard] at h ⊢ <;>
    rw [h.2.symm]
  rfl

/-- The run continues through the ballot, predicate test and branch whenever
it reaches a later point or exits without a further step at any one of them. -/
theorem ballot_next {rs : List (StepOut Loc)} {i : Nat} (x : Tape e rs)
    (h : ballotJump e.code v dest) (hi : i < rs.length) (hp : (x.st i).pc = v)
    (hnext : ∀ j : Nat, j < 3 → i+j < rs.length →
      (∀ k ≤ j, (x.st (i+k)).pc = v+k) → i+j+1 < rs.length ∨ Exited e (x.st rs.length)) :
    i+3 < rs.length ∧ (x.st (i+1)).pc = v+1 ∧ (x.st (i+2)).pc = v+2 ∧
      ∃ r o ins, rs[i]? = some r ∧ MeetR r (e.meet (x.st i).meets) o ins ∧
        (x.st (i+3)).pc = if votePred ins = 0 then v+3 else dest := by
  obtain ⟨d,p,a,b,m,h0,h1,h2,h3,h4⟩ := ballotCode h
  have more {j} (hj : j < 3) (hl : i+j < rs.length) (he : ∀ k ≤ j, (x.st (i+k)).pc = v+k)
      (hx : e.code[(x.st (i+j+1)).pc]?.isSome) : i+j+1 < rs.length := by
    rcases hnext j hj hl he with hl | hex
    · exact hl
    by_contra hni
    rw [show i+j+1 = rs.length by omega,hex] at hx
    contradiction
  have hri := List.getElem?_eq_getElem hi
  rcases ballotStep (by rw [hp]; exact h0) (x.step hri) with hbad | ⟨hs1,o,ins,hm,hreg⟩
  · have hl := more (j := 0) (by decide) hi (by intro k hk; interval_cases k; exact hp) (by rw [hbad,hp,h0]; rfl)
    have hh := (stepFacts (x.step hri))
    obtain ⟨_,g,z,hz,hf⟩ := hh
    rw [hp,h0] at hz
    cases hz
    have hpc := hf.pc (x.fault_free hl)
    simp [nextPc,Guard.eval,hbad] at hpc
  rw [hp] at hs1
  have hl1 := more (j := 0) (by decide) hi (by intro k hk; interval_cases k; exact hp) (by rw [hs1,h1]; rfl)
  obtain ⟨hs2,hreg'⟩ := predicateStep (by rw [hs1]; exact h1)
    (x.step (List.getElem?_eq_getElem hl1)) hreg
  rw [hs1] at hs2
  have hl2 := more (j := 1) (by decide) hl1
    (by intro k hk; interval_cases k; exact hp; exact hs1) (by rw [hs2,h2]; rfl)
  have hs3 := branchStep (by rw [hs2]; exact h2) (x.step (List.getElem?_eq_getElem hl2)) hreg'
  rw [hs2] at hs3
  have hl3 := more (j := 2) (by decide) hl2
    (by intro k hk; interval_cases k; exact hp; exact hs1; exact hs2) (by rw [hs3]; split <;> assumption)
  exact ⟨hl3,hs1,hs2,_,o,ins,hri,hm,hs3⟩

end Lachesis.Warp
