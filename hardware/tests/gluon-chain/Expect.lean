import Proofs.Kernels.GluonBlockedMatmul.Spec
import FloatLib.Floats.Formats.BinaryInterchange.Model.RealSemantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Lachesis Lachesis.Numerics
open FloatLib.Floats.Formats.BinaryInterchange

set_option maxHeartbeats 1000000

def smallA (k : Nat) : Nat := if k = 16 then 0x0001 else 0
def smallB (k : Nat) : Nat := if k = 16 then 0x3c00 else 0
def cancelA (k : Nat) : Nat := if k = 0 then 0x7800 else if k = 127 then 0xf800 else 0x57ff
def cancelB (k : Nat) : Nat := if k = 0 ∨ k = 127 then 0x7800 else 0x3c00

def runF32 (step : Nat → Nat → Option Nat) : Option Nat :=
  (List.range 8).foldlM step 0

def runMma (step : Nat → Nat → Option Nat) : Option Nat :=
  (runF32 step).bind (cvtFloat .binary32 .binary16 .nearest false)

def measured (a b : Nat → Nat) (acc tile : Nat) : Option Nat :=
  Numerics.dot Proofs.f16TcKey blackwell
    ⟨(List.range 16).map (fun k => a (16 * tile + k)), operand_length⟩
    ⟨(List.range 16).map (fun k => b (16 * tile + k)), operand_length⟩ acc

def serialRz (a b : Nat → Nat) (acc tile : Nat) : Option Nat :=
  (List.range 16).foldlM (fun sum k => do
    let x ← cvtFloat .binary16 .binary32 .nearest false (a (16 * tile + k))
    let y ← cvtFloat .binary16 .binary32 .nearest false (b (16 * tile + k))
    (← compute .binary32 "fma" .towardZero false [x, y, sum])) acc

def windowA (slot survivor k : Nat) : Nat :=
  if k = 0 then 0x7800 else if k = slot then 0xf800 else if k = slot + 1 then survivor else 0

def windowB (slot k : Nat) : Nat :=
  if k = 0 ∨ k = slot then 0x7800 else if k = slot + 1 then 0x3c00 else 0

def edgeA (k : Nat) : Nat :=
  if k = 0 then 0x7800 else if k = 112 then 0xf800 else if k = 113 then 0x7bff else if k = 114 then 0x4c00 else 0

def edgeB (k : Nat) : Nat :=
  if k = 0 ∨ k = 112 then 0x7800 else if k = 113 ∨ k = 114 then 0x3c00 else 0

theorem hardware_test_predictions :
    runMma (measured (fun _ => 0x03ff) (fun _ => 0x03ff)) = some 0x0008 ∧
    (([16, 64, 112] : List Nat).all fun k =>
      runMma (measured (windowA k 0x5000) (windowB k)) == some 0x5000 &&
      runMma (measured (windowA k 0x4c00) (windowB k)) == some 0x0000) = true ∧
    runMma (measured edgeA edgeB) = some 0x7bff ∧
    runMma (serialRz edgeA edgeB) = some 0x7c00 ∧
    runF32 (measured smallA smallB) = some 0x33800000 ∧
    runF32 (measured (windowA 64 0x5000) (windowB 64)) = some 0x42000000 ∧
    runF32 (measured (windowA 64 0x4c00) (windowB 64)) = some 0x00000000 ∧
    runF32 (measured cancelA cancelB) = some 0x463c8000 ∧
    runF32 (measured edgeA edgeB) = some 0x477fe000 := by
  native_decide

/- The arithmetic and directed checks above come from D15CHK1's FloatBoundProbe.lean.
   The driver below applies that same fold to every cell of each A/B file record. -/

open Proofs.Rungs.GluonBlockedMatmul (elemNoOverflow finite16)
open scoped BigOperators

theorem elemNoOverflow_iff (a b : Nat → Nat) :
    elemNoOverflow a b ↔
      ∃ out, runMma (measured a b) = some out ∧ finite16 out := by
  rfl

noncomputable abbrev halfReal (bits : Nat) : ℝ :=
  Model.toReal (Model.ofNatBits (fmt := FloatFormat.binary16) bits)

/-- One binary16 input measured in units of 2^-24 gives its raw-exponent
magnitude in the same units. -/
theorem scale_units (x : ℝ) :
    Proofs.f16Scale (x / 2^24) = (if x = 0 then 0 else max |x| 1024) / 2^24 := by
  by_cases hz : x = 0
  · simp [hz, Proofs.f16Scale]
  · have hpos : (0 : ℝ) < 2^24 := by positivity
    simp only [Proofs.f16Scale, ite_eq_right hz, ite_eq_right (div_ne_zero hz hpos.ne')]
    rw [abs_div, abs_of_pos hpos,
      show (2 : ℝ)^(-14 : ℤ) = 1024 / 2^24 by norm_num,
      max_div_div_right hpos.le]

/-- Integer product sums measured in units of 2^-48 give the numerator used by
the report, together with the exact final term below one unit of its error. -/
theorem bound_units (a b : Nat → Nat) (d p s : ℝ)
    (hd : (∑ k ∈ Finset.range 128, halfReal (a k) * halfReal (b k)) = d / 2^48)
    (hp : (∑ k ∈ Finset.range 128, |halfReal (a k) * halfReal (b k)|) = p / 2^48)
    (hs : (∑ k ∈ Finset.range 128,
      Proofs.f16Scale (halfReal (a k)) * Proofs.f16Scale (halfReal (b k))) = s / 2^48) :
    Proofs.Rungs.GluonBlockedMatmul.f16OutputBound 8 a b =
      ((40 * p + 4 * s) * 2049 + |d| * 2^23 + 2^57) / 2^82 + 40 * 2049 / 2^160 := by
  change Proofs.f16OutputBound 8 a b = _
  unfold Proofs.f16OutputBound Proofs.mmaBound
  change _ * (∑ k ∈ Finset.range 128, |halfReal (a k) * halfReal (b k)|) +
    _ * (∑ k ∈ Finset.range 128,
      Proofs.f16Scale (halfReal (a k)) * Proofs.f16Scale (halfReal (b k))) + _ +
    _ * (|(∑ k ∈ Finset.range 128, halfReal (a k) * halfReal (b k))| +
      (_ * (∑ k ∈ Finset.range 128, |halfReal (a k) * halfReal (b k)|) +
       _ * (∑ k ∈ Finset.range 128,
         Proofs.f16Scale (halfReal (a k)) * Proofs.f16Scale (halfReal (b k))) + _)) + _ = _
  rw [hd, hp, hs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2^48)]
  norm_num
  ring

/-- The report compares integer errors and bound numerators. The positive
remainder in `bound_units` is smaller than one increment of either integer. -/
theorem beyond_bound_units (error bound : ℤ) :
    (bound : ℝ) / 2^82 + 40 * 2049 / 2^160 < (error : ℝ) / 2^82 ↔ bound < error := by
  have hlo : (0 : ℝ) < 40 * 2049 / 2^160 := by norm_num
  have hhi : (40 * 2049 / 2^160 : ℝ) < 1 / 2^82 := by norm_num
  have hpos : (0 : ℝ) < 2^82 := by positivity
  constructor
  · intro h
    have h' := (div_lt_div_iff_of_pos_right hpos).mp (lt_trans (lt_add_of_pos_right _ hlo) h)
    exact_mod_cast h'
  · intro h
    have hstep : bound + 1 ≤ error := by omega
    have hreal : (bound : ℝ) + 1 ≤ (error : ℝ) := by exact_mod_cast hstep
    calc
      (bound : ℝ) / 2^82 + 40 * 2049 / 2^160 <
          (bound : ℝ) / 2^82 + 1 / 2^82 := by linarith only [hhi]
      _ = ((bound : ℝ) + 1) / 2^82 := (add_div _ _ _).symm
      _ ≤ (error : ℝ) / 2^82 := div_le_div_of_nonneg_right hreal hpos.le

#print axioms hardware_test_predictions
#print axioms elemNoOverflow_iff
#print axioms scale_units
#print axioms bound_units
#print axioms beyond_bound_units

def wordAt (data : ByteArray) (off : Nat) : Nat :=
  data[off]!.toNat + 256 * data[off + 1]!.toNat

def appendHalf (data : ByteArray) (half : Nat) : ByteArray :=
  (data.push half.toUInt8).push (half / 256).toUInt8

def outputTile (input : ByteArray) (start : Nat) : IO ByteArray := do
  let mut result := ByteArray.emptyWithCapacity 8192
  for i in [:64] do
    let a := fun k => wordAt input (start + 2 * (128 * i + k))
    for j in [:64] do
      let b := fun k => wordAt input (start + 16384 + 2 * (64 * k + j))
      let some out := runMma (measured a b)
        | throw <| IO.userError s!"D15 undefined at record {start / 32768}, cell ({i},{j})"
      result := appendHalf result out
  return result

def main (args : List String) : IO Unit := do
  let [source, target] := args
    | throw <| IO.userError "usage: lean --run Expect.lean INPUTS -o=MODEL"
  let some name := target.dropPrefix? "-o="
    | throw <| IO.userError "expected -o=MODEL"
  let input ← IO.FS.readBinFile source
  if input.size == 0 || input.size % 32768 != 0 then
    throw <| IO.userError s!"invalid A/B file size: {input.size}"
  let output ← IO.FS.Handle.mk name.toString .write
  let count := input.size / 32768
  -- Evaluate independent tiles in groups of four and write in launch order.
  let groups := (count + 3) / 4
  for group in [:groups] do
    let start := 4 * group
    let stop := min (start + 4) count
    let tasks ← (List.range' start (stop - start)).mapM fun record =>
      IO.asTask (prio := .dedicated) (outputTile input (32768 * record))
    for task in tasks do
      output.write (← IO.ofExcept task.get)
    if stop % 32 == 0 then
      IO.println s!"D15 computed through record {stop}"
  IO.println s!"D15 computed {count} tiles"
