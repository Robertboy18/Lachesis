import Proofs.FA4Clc.Contract
import Proofs.FA4Clc.Write.Formula
import Proofs.Kit.Barriers.Dispatch.Agreement
import Proofs.Kit.Launch
import Proofs.FA4.Output

/-!
# Tile coordinates and ownership from the launch contract
-/

namespace Lachesis.FA4Clc.Proof.Out

open Flow Flow.Barriers Flow.Barriers.Walk Front
open FA4 (arg Divider Reaches lseAt seqQ mapAt)

abbrev Point := Nat × Nat × Nat

def flat (ℓ : KLaunch) := linearIndex (blocks ℓ,heads ℓ,ℓ.grid.2.2)
def strip (ℓ : KLaunch) (p : Point) := dec (blocks ℓ) (pairs ℓ) (minor ℓ) (flat ℓ p)

def query (ℓ : KLaunch) (p : Point) := blocks ℓ - 1 - (strip ℓ p).1
def head (ℓ : KLaunch) (p : Point) := (strip ℓ p).2 % heads ℓ
def batch (ℓ : KLaunch) (p : Point) := (strip ℓ p).2 / heads ℓ

variable {ℓ : KLaunch} {d : KDecoded} {p q : Point}

theorem _root_.Lachesis.FA4Clc.Contract.positive (h : Contract ℓ d) : 0 < minor ℓ ∧ 0 < heads ℓ :=
  ⟨h.sections.2.1 ▸ h.dividers.2.1.1,h.sections.1 ▸ h.dividers.1.1⟩

theorem _root_.Lachesis.FA4Clc.Contract.limit (h : Contract ℓ d) (hp : Inside ℓ.grid p) :
    Out.flat ℓ p < pairs ℓ * blocks ℓ ∧ pairs ℓ ≤ 2^31 := by
  have lt : Inside (blocks ℓ,heads ℓ,ℓ.grid.2.2) p := ⟨hp.1.trans_le h.grid.1,hp.2.1.trans_le h.grid.2,hp.2.2⟩
  have max := h.schedule
  refine ⟨?_,(Nat.le_mul_of_pos_left _ ((Nat.zero_le _).trans_lt lt.1)).trans max⟩
  rw [Nat.mul_comm]
  simpa only [Out.flat,pairs,batches,PTX.vol,Nat.mul_assoc] using lt.linear.1

theorem _root_.Lachesis.FA4Clc.Contract.range (h : Contract ℓ d) (hp : Inside ℓ.grid p) :
    (strip ℓ p).1 < blocks ℓ ∧ (strip ℓ p).2 < pairs ℓ := by
  apply dec_range h.positive.1 ((Nat.zero_le _).trans_lt (hp.1.trans_le h.grid.1))
  rw [Nat.mul_comm]
  exact (h.limit hp).1

theorem _root_.Lachesis.FA4Clc.Contract.bounds (h : Contract ℓ d) (hp : Inside ℓ.grid p) :
    256 * query ℓ p + 255 < 2^31 ∧ head ℓ p < heads ℓ ∧ batch ℓ p < ℓ.grid.2.2 ∧
      head ℓ p < 2^31 ∧ batch ℓ p < 2^31 := by
  obtain ⟨a,b⟩ := h.range hp
  have lt := b.trans_le (h.limit hp).2
  refine ⟨?_,Nat.mod_lt _ h.positive.2,(Nat.div_lt_iff_lt_mul h.positive.2).mpr ?_,
    (Nat.mod_le _ _).trans_lt lt,(Nat.div_le_self _ _).trans_lt lt⟩
  · unfold query; have := h.rows; omega
  rw [Nat.mul_comm]
  exact b

theorem _root_.Lachesis.FA4Clc.Contract.equal (h : Contract ℓ d) (x : Inside ℓ.grid p) (y : Inside ℓ.grid q)
    (e : query ℓ p = query ℓ q) (f : head ℓ p = head ℓ q) (g : batch ℓ p = batch ℓ q) :
    strip ℓ p = strip ℓ q := by
  have hx := (h.range x).1
  have hy := (h.range y).1
  apply Prod.ext
  · unfold query at e; omega
  exact (Nat.mod_add_div _ (heads ℓ)).symm.trans
    ((congrArg₂ (· + ·) f (congrArg (heads ℓ * ·) g)).trans (Nat.mod_add_div _ _))

end Lachesis.FA4Clc.Proof.Out
