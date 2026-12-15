import Proofs.FA4.Output.Soft.Mask
import Proofs.Kit.Value.Registers.Values

/-!
# The four max chains in a key block

The shape is stated once. With origins it checks the actual decoded reduction.
With sets of words it gives a formula on the masked scores and the previous
maximum alone, including the model's choices at exceptional inputs.
-/

namespace Lachesis.FA4.Out.Softmax

open Lachesis.Flow
open Lachesis.Front (KDecoded KLaunch Loc)

def single (o : Float.Arith) : AluOp := .flt o Float.f32 1 .rn false false

def pick (k : Nat) : AluOp := single (.pick true false k)

def arm {α : Type} (op : AluOp → List α → α) (peel : Bool) (old : α)
    (scores : Nat → α) (a : Nat) : Nat → α
  | 0 =>
    if !peel && a == 0 then op (pick 3) [old,scores (2*a),scores (2*a+1)]
    else op (pick 2) [scores (2*a),scores (2*a+1)]
  | j+1 =>
    op (pick 3) [arm op peel old scores a j,scores (8*(j+1)+2*a),scores (8*(j+1)+2*a+1)]

def peakArgs {α : Type} (op : AluOp → List α → α) (peel : Bool)
    (old : α) (scores : Nat → α) : List α :=
  let r := fun a => arm op peel old scores a 15
  [op (pick 2) [r 0,r 1], r 2, r 3]

def Peak (peel : Bool) (old : Nat) (scores : Nat → Nat) (m : Nat) : Prop :=
  m ∈ (pick 3).image (peakArgs AluOp.image peel {old} (fun j => {scores j}))

def inputs (peel : Bool) : List Origin := peakArgs Origin.alu peel (reg 2458) (operand peel)

variable {ℓ : KLaunch} {d : KDecoded} {runs : Thread ℓ → List (StepOut Loc)} {f : Profile ℓ runs}
  {t : Thread ℓ} {c : Nat} {b : Matrix.Block ℓ c} {x : ThreadTape d runs t}
  {i old m : Nat} {S : Nat → Nat} {peel : Bool}

theorem Visit.peak (v : Visit b f x i) (s : Setup x i) (h : Scores b t f S)
    (hp : peel = false → (x.st i).regs 2458 = some old)
    (he : Origin.Gives x i (.alu (pick 3) (inputs peel)) m) :
    Peak peel old (Softmax.score ℓ peel S) m := by
  let sc := fun j => ({Softmax.score ℓ peel S j} : Set Nat)
  have hs (j) (hj : j < 128) : Origin.Refines x i (operand peel j) (sc j) :=
    fun _ h' => v.scalar s h hj h'
  have ha (a) (hu : a < 4) (k) (hk : k ≤ 15) :
      Origin.Refines x i (arm Origin.alu peel (reg 2458) (operand peel) a k)
        (arm AluOp.image peel {old} sc a k) := by
    induction k with
    | zero =>
      rw [arm,arm]
      split
      · rename_i hr
        exact .alu _ (.cons (.reg (hp (by simp only [Bool.and_eq_true] at hr; simpa using hr.1)))
          (.cons (hs _ (by omega)) (.cons (hs _ (by omega)) .nil)))
      · exact .alu _ (.cons (hs _ (by omega)) (.cons (hs _ (by omega)) .nil))
    | succ k ih =>
      rw [arm,arm]
      exact .alu _ (.cons (ih (by omega)) (.cons (hs _ (by omega)) (.cons (hs _ (by omega)) .nil)))
  have hr (a) (hu : a < 4) := ha a hu 15 le_rfl
  have hv : Origin.Refines x i (.alu (pick 3) (inputs peel)) ((pick 3).image
      (peakArgs AluOp.image peel {old} sc)) :=
    .alu _ (.cons (.alu _ (.cons (hr 0 (by decide)) (.cons (hr 1 (by decide)) .nil)))
      (.cons (hr 2 (by decide)) (.cons (hr 3 (by decide)) .nil)))
  exact hv he

end Lachesis.FA4.Out.Softmax
