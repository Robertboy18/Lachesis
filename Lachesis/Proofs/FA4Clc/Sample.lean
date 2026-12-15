import Proofs.FA4.Host
import Proofs.FA4Clc.Contract

/-!
# Three launches of the causal kernel

The four maps, allocation and LSE layout are the same as in the static
kernel's examples. Only the scheduler slots and the grid change. The
second launch exercises a short section, the third a causal mask covering
every key in three of its query blocks.
-/

namespace Lachesis.FA4Clc

open Lachesis.Front
open FA4 (Host arg)

private def arguments (x : Host) (w : Nat) : List Nat :=
  let pairs := x.nh * x.nb
  (FA4.launch x).args.take 12 ++
    [0, 0, x.qBlocks, x.nh, 0, w, FA4.divider x.nh, 0, FA4.divider w, 0,
      FA4.divider (w * x.qBlocks), 0, FA4.divider (max (pairs % w) 1), 0, pairs / w, 0, 0, 0]

/-- One CTA per tile in the grid, with L2 sections of width `w`. -/
def launch (sq sk nh nb w : Nat) : KLaunch :=
  let x := Host.packed 1 sq sk nh nb
  {FA4.launch x with grid := (x.qBlocks, nh, nb), args := arguments x w}

/-- The captured lengths, two heads and one batch. -/
def one : KLaunch := launch 512 768 2 1 2

/-- One full section and one short section. -/
def two : KLaunch := launch 1024 1024 1 3 2

/-- Queries longer than keys. -/
def three : KLaunch := launch 1024 256 1 1 1

theorem shapes : (one.grid, tiles one, two.grid, tiles two, arg two 22 0 4, arg two 26 0 4) =
    ((2, 2, 1), 4, (4, 1, 3), 12, 8, 1) ∧ (three.grid, tiles three) = ((4, 1, 1), 4) := by decide

/-- The launch's response decoder accepts success naming the CTA at (1, 0, 0). -/
theorem cancels_other {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    (one.prog d).answer (2 ^ 64 + 1) = some (some 1) := by
  simp only [KLaunch.prog,KLaunch.clusters,(single_of hd).1]
  decide

/-- K:fa4-clc-causal:473–509. Both ceilings use signed 32-bit words.
The kernel peels a first iteration even when the count is nonpositive. -/
def keyBlocks (ℓ : KLaunch) (m : Nat) : Int :=
  let stop := ofInt 32 ((arg ℓ 1 0 4 : Int) - FA4.seqQ ℓ + 256 * (m + 1))
  min (FA4.keyBlocks ℓ) ((toInt 32 stop + 127) / 128)

theorem key_blocks : (List.range (blocks one)).map (keyBlocks one) = [4, 6] ∧
    (List.range (blocks two)).map (keyBlocks two) = [2, 4, 6, 8] ∧
    (List.range (blocks three)).map (keyBlocks three) = [-4, -2, 0, 2] := by decide

variable {d : KDecoded}

private theorem buffers (hd : decodeKernelText text = .ok d) {x : Host} (hx : x.Range) (w : Nat)
    (nh : x.nh ≤ 65535) (nb : x.nb ≤ 65535)
    (fits : ∀ p ∈ (paramLayout.map Prod.snd).zip (arguments x w), p.2 < 256 ^ p.1) :
    FA4.Forward {FA4.launch x with grid := (x.qBlocks,x.nh,x.nb), args := arguments x w}
      d x.qBlocks x.nh x.nb := by
  have top : x.qBlocks < 2^31 := by have := hx.rows_fit; omega
  apply hx.forward
  · exact hx.admits_at (FA4.of_decode params_of hd) (FA4.of_decode no_globals hd)
      ⟨congrArg Prod.fst (FA4.of_decode dirs_of hd),(single_of hd).1⟩ (by decide)
      ⟨hx.blocks_pos,top,hx.heads_pos,nh,hx.batches_pos,nb⟩ rfl fits
  · intro i hi
    rw [mapAt_eq hd]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> rfl
  · exact hx.seqQ_eq
  · exact hx.lse_eq

private theorem divided {ℓ : KLaunch} {i : Nat}
    (word : ℓ.args.getD i 0 = FA4.divider (arg ℓ i 0 4)) (pos : 0 < arg ℓ i 0 4) :
    FA4.Divider ℓ i :=
  (FA4.divider_of (pad := 0) word pos (Nat.mod_lt _ (by decide : 0 < 256^4)) (by decide)).2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem contract_sat (hd : decodeKernelText text = .ok d) :
    Contract one d ∧ Contract two d ∧ Contract three d := by
  refine ⟨⟨buffers hd (x := Host.packed 1 512 768 2 1) ?_ 2 (by decide) (by decide) (by decide),
      by decide, by decide, ?_, by decide⟩,
    ⟨buffers hd (x := Host.packed 1 1024 1024 1 3) ?_ 2 (by decide) (by decide) (by decide),
      by decide, by decide, ?_, by decide⟩,
    ⟨buffers hd (x := Host.packed 1 1024 256 1 1) ?_ 1 (by decide) (by decide) (by decide),
      by decide, by decide, ?_, by decide⟩⟩
  all_goals
    first
    | refine ⟨?_,?_,?_,?_⟩ <;> exact divided (by decide) (by decide)
    | constructor <;> first | decide | simp [KLaunch.Written, KLaunch.Buffer, Front.Apart,
        FA4.launch, Host.packed, Host.view, Host.Row, FA4.Out.elemAddr, FA4.mapRows, Host.lseVector, FA4.tensor,
        sharedGeneric, localGeneric]
    all_goals (repeat' first | apply And.intro | intro) <;> omega

#print axioms shapes
#print axioms cancels_other
#print axioms key_blocks
#print axioms contract_sat

end Lachesis.FA4Clc
