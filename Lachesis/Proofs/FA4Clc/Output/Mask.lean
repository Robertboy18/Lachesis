import Proofs.FA4Clc.Output.Visits
import Proofs.Kit.Barriers.Split
import Proofs.FA4.Output.Soft.Mask

/-!
# The two mask computations

On the first block the limit is the smaller of the remaining key count
and the inclusive diagonal. A subsequent masked block is entirely below
the key count, so the subtraction can use the diagonal alone. Both form
one shift per group of 32 columns and use the same three bit tests as
the non-causal kernel.
-/

namespace Lachesis.FA4Clc.Mask

open Front Flow
open FA4 (seqQ)
open FA4.Out (seqK)
open FA4.Out.Softmax (nonnegative_max)

def base {α : Type} (op : AluOp → List α → α) (lit : Nat → α) (idx : α) : α :=
  op (.shl 32) [op (.max 32 true) [idx,lit 0],lit 7]

/-- K:fa4-clc-causal:2008–2018 and :3543–3546. The middle path
takes the already formed sum of the key length and the row index. -/
def limit {α : Type} (op : AluOp → List α → α) (lit : Nat → α)
    (peel : Bool) (q k row idx : α) : α :=
  let b := base op lit idx
  if peel then
    let remaining := op (.sub 32) [k,b]
    let endPos := op (.add 32) [op (.add 32) [op (.sub 32) [row,q],remaining],lit 1]
    op (.min 32 true) [endPos,remaining]
  else op (.sub 32) [row,op (.add 32) [q,b]]

def distance {α : Type} (op : AluOp → List α → α) (lit : Nat → α)
    (peel : Bool) (u : Nat) (m : α) : α :=
  op (.max 32 true) [op (.sub 32) [lit (32*(u+1) - (!peel).toNat),m],lit 0]

variable {ℓ : KLaunch} {d : KDecoded} {i z idx u : Nat}

theorem key_base (hs : TileShape ℓ d) (hi : i < seqQ ℓ) (hz : z < visits ℓ i)
    (hidx : toInt 32 idx = keyBlocks ℓ (i/256) - 1 - (z:Int)) :
    base AluOp.apply id idx = 128*(visits ℓ i-1-z) := by
  have hv := hs.visit_bounds hi
  have h : (toInt 32 idx).toNat = visits ℓ i - 1 - z := by
    unfold visits at *; omega
  unfold base
  simp only [id,nonnegative_max,h]
  change ((visits ℓ i-1-z) <<< 7)%2^32 = _
  rw [Nat.shiftLeft_eq]; omega

private theorem signed_sub (x y : Nat)
    (h : -(2^31) ≤ toInt 32 x-toInt 32 y ∧ toInt 32 x-toInt 32 y < 2^31) :
    toInt 32 ((AluOp.sub 32).apply [x,y]) = toInt 32 x-toInt 32 y := by
  change toInt 32 (ofInt 32 ((x:Int)-y)) = _
  simp only [toInt,ofInt] at *
  split_ifs at * <;> omega

private theorem signed_add (x y : Nat)
    (h : -(2^31) ≤ toInt 32 x+toInt 32 y ∧ toInt 32 x+toInt 32 y < 2^31) :
    toInt 32 ((AluOp.add 32).apply [x,y]) = toInt 32 x+toInt 32 y := by
  change toInt 32 ((x+y)%2^32) = _
  simp only [toInt] at *
  split_ifs at * <;> omega

/-- K:2008–2019 and :3543–3547. One integer d describes both
paths after accounting for the middle path's exclusive endpoint. -/
theorem shift (hs : TileShape ℓ d) (hi : i < seqQ ℓ) (hz : z < visits ℓ i)
    (hidx : toInt 32 idx = keyBlocks ℓ (i/256) - 1 - (z:Int)) (hu : u < 4) :
    let b := 128*(visits ℓ i-1-z)
    let p := z == 0
    let r := if p then i else (AluOp.add 32).apply [seqK ℓ,i]
    let m := limit AluOp.apply id p (seqQ ℓ) (seqK ℓ) r idx
    let a := distance AluOp.apply id p u m
    a < 2^32 ∧ ∀ k < 32, (32 ≤ a+k ↔ kept ℓ i ≤ b+32*u+k) := by
  intro b p r m a
  have h₀ := hs.keys
  have h₁ := hs.signed
  have h₂ := hs.distance
  have hv := (hs.visit_bounds hi).2.2.2
  unfold diagonal at hv
  have hb : b ≤ seqK ℓ ∧ (b = 0 ∨ (b:Int) < diagonal ℓ (i/256)) := by
    unfold b diagonal; omega
  have hb' : toInt 32 b = b := toInt_small (by omega)
  have hd : -(2^31) + 128 ≤ (seqK ℓ:Int)+i-seqQ ℓ-b ∧
      (seqK ℓ:Int)+i-seqQ ℓ-b < 2^31-1 := by
    unfold diagonal at hb; omega
  have hq := toInt_small h₁
  have hk := toInt_small (show seqK ℓ < 2^31 by omega)
  have hr := toInt_small (show i < 2^31 by omega)
  have hb₀ : base AluOp.apply id idx = b := key_base hs hi hz hidx
  have hm : toInt 32 m = (seqK ℓ:Int)+i-seqQ ℓ-b+p.toNat := by
    unfold m limit
    rw [hb₀]
    cases hp : p with
    | true =>
      simp only [r,hp,ite_true,id,Bool.toNat_true,Nat.cast_one]
      have rem := signed_sub (seqK ℓ) b (by omega)
      have row := signed_sub i (seqQ ℓ) (by omega)
      have endp := signed_add ((AluOp.sub 32).apply [i,seqQ ℓ])
        ((AluOp.sub 32).apply [seqK ℓ,b]) (by omega)
      rw [signed_min,signed_add _ 1 (by rw [show toInt 32 1 = 1 from rfl]; omega),
        show toInt 32 1 = 1 from rfl]
      omega
    | false =>
      simp only [r,hp,Bool.false_eq_true,ite_false,Bool.toNat_false,Nat.cast_zero,add_zero]
      change toInt 32 (ofInt 32 ((((seqK ℓ+i)%2^32 : Nat):Int) - ((seqQ ℓ+b)%2^32 : Nat))) = _
      unfold ofInt toInt
      split <;> omega
  have ht : 32*(u+1) - (!p).toNat < 2^31 := by cases p <;> simp <;> omega
  have ha : a = ((32*((u:Int)+1)-1) - ((seqK ℓ:Int)+i-seqQ ℓ-b)).toNat := by
    have he := toInt_small ht
    have hp : p.toNat + (!p).toNat = 1 := by cases p <;> rfl
    unfold a distance
    simp only [id,nonnegative_max]
    rw [signed_sub _ _ (by omega)]
    omega
  unfold kept
  rw [ha]; constructor
  · omega
  intro k hk'; omega

#print axioms key_base
#print axioms shift

end Lachesis.FA4Clc.Mask
