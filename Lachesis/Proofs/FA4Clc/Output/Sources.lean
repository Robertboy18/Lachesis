import Proofs.FA4Clc.Output.Graph
import Proofs.FA4.Output.Maximum

/-! # From observed registers to the active columns of the three paths -/

namespace Lachesis.FA4Clc.Proof.Stage

open Front Flow
open Flow.Origin (Refines)
open FA4 (Thread ThreadTape arg seqQ)
open FA4.Out (seqK)
open FA4.Out.Softmax

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)}
  {t : Thread ℓ} {x : ThreadTape d runs t} {n i u idx z : Nat} {p : Bool}

def position (i : Nat) (p : Bool) (ℓ : KLaunch) :=
  if p then i else (AluOp.add 32).apply [seqK ℓ,i]

/-- Registers that contribute to the shift. The first path computes
the absolute row, the second already has its sum with the key count. -/
structure Inputs (x : ThreadTape d runs t) (n i idx : Nat) (p : Bool) : Prop where
  queries : (x.st n).regs 4 = some (seqQ ℓ)
  keys : p → (x.st n).regs 5 = some (seqK ℓ)
  key : (x.st n).regs (if p then 1078 else 2770) = some idx
  atRow : Refines x n (if p then row else reg 2755) {position i p ℓ}

private theorem Inputs.word (h : Inputs x n i idx p) :
    Refines x n (group p u) {maskWord (Mask.distance AluOp.apply id p u
      (Mask.limit AluOp.apply id p (seqQ ℓ) (seqK ℓ) (position i p ℓ) idx))} := by
  have hb : Refines x n (Mask.base Origin.alu imm (reg (if p then 1078 else 2770)))
      {Mask.base AluOp.apply id idx} :=
    .binary rfl (.binary rfl (.reg h.key) (.imm 0)) (.imm 7)
  have hq : Refines x n (reg 4) {seqQ ℓ} := .reg h.queries
  have hm : Refines x n (Mask.limit Origin.alu imm p (reg 4) (reg 5)
      (if p then row else reg 2755) (reg (if p then 1078 else 2770)))
      {Mask.limit AluOp.apply id p (seqQ ℓ) (seqK ℓ) (position i p ℓ) idx} := by
    cases p
    · exact .binary rfl h.atRow (.binary rfl hq hb)
    · have rem := Refines.binary (o:=.sub 32) rfl (Refines.reg (h.keys rfl)) hb
      exact .binary rfl (.binary rfl (.binary rfl (.binary rfl h.atRow hq) rem) (.imm 1)) rem
  exact .binary rfl (.mov (.imm 0xffffffff))
    (.binary rfl (.binary rfl (.imm _) hm) (.imm 0))

def selected (ℓ : KLaunch) (i z : Nat) (S : Nat → Nat) (k : Nat) :=
  if 128*(visits ℓ i-1-z)+k < kept ℓ i then S k else 0xff800000

variable {s : Stage} {S : Nat → Nat}

theorem sources (hs : TileShape ℓ d) (hi : i < seqQ ℓ) (hz : z < visits ℓ i)
    (hp : s.first = (z == 0)) (cells : Cells x n S)
    (ha : (x.st n).regs s.spec.scale = some (arg ℓ 9 0 4))
    (hv : s.first → (x.st n).regs 1044 = some (cat 32 (arg ℓ 9 0 4) (arg ℓ 9 0 4)))
    (plain : s = .plain → 128*(visits ℓ i-1-z)+128 ≤ kept ℓ i)
    (masked : s ≠ .plain → ∃ idx, Inputs x n i idx s.first ∧
      toInt 32 idx = keyBlocks ℓ (i/256)-1-(z:Int)) :
    Sources s.spec x n (selected ℓ i z S) := by
  by_cases hu : s = .plain
  · have all := plain hu
    subst s
    have h : ∀ k < 128, selected ℓ i z S k = S k := by
      intro k hk; exact ite_eq_left (by omega)
    refine ⟨ha,.pack (.reg ha) (.reg ha) 32,?_,?_⟩
    · intro j hj
      rw [h j hj]
      exact fun _ he => cells.raw hj he
    · intro _ k hk
      rw [h _ (by omega),h _ (by omega)]
      exact fun _ he => (cells.pair hk he).1
  obtain ⟨idx,hin,hidx⟩ := masked hu
  have mask : s.spec.mask = some (group s.first) := by simp [spec,hu]
  refine ⟨ha,?_,?_,fun h => nomatch mask.symm.trans h⟩
  · cases s
    · exact .reg (hv rfl)
    · exact .pack (.reg ha) (.reg ha) 32
    contradiction
  intro j hj w hw
  simp only [Layout.scalar,mask] at hw
  rw [hp] at hin hw
  obtain ⟨bound,cut⟩ := Mask.shift hs hi hz hidx (show j/32 < 4 by omega)
  have he := mask_select bound (fun _ h => hin.word h) (fun _ => cells.raw hj) hw
  simp only [cut _ (Nat.mod_lt j (by decide : 0 < 32)),Nat.add_assoc,Nat.div_add_mod] at he
  change w = selected ℓ i z S j
  rw [he,selected]
  split_ifs <;> first | rfl | omega

#print axioms sources
end Lachesis.FA4Clc.Proof.Stage
