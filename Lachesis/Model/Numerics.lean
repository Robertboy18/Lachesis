import Model.Float

/-!
# MMA arithmetic (`Numerics`)

This module defines what a matrix multiply-accumulate computes. PTX leaves it open for `mma.sync` ("the accumulation
order, rounding and handling of subnormal inputs are unspecified", S:34253–34277) and says nothing for `tcgen05.mma`
(S:43942–44200). The model uses the function the hardware records measured: MMA-Sim's (Xie et al., arXiv 2511.10909,
at commit 44b3ac0), with each architecture's parameters (`Arch`), on the measured paths only (`paths`). `dot` computes
one element of D, as the next section describes, and `Key.check` gives a path's function.

Departure from PTX (premise, both): D15. An MMA computes the measured function, MMA-Sim's with its architecture's
parameters, where PTX leaves accumulation order, rounding and subnormal handling open. A path the records leave open has
no function (`Key.check`), so the MMA has no step there and the program is undefined (`Mma.arith`). The open paths are
mixed A and B types or mixed C and D types, an `.f16` D on `tcgen05.mma`, `kind::tf32`, other values of K, `tcgen05.mma`
off the B300, and `mma.sync` off the A100, the H200 and the B300. E5M2, fp6 and fp4 operands have no function either,
since their instruction-descriptor codes name no format here (`MmaKind.elt`). Block-scaled, sparse and integer kinds are
left to the decoder to refuse by name. PTX: S:34253–34277, S:43942–44200. Basis: hardware records of `tcgen05.mma` on
the B300 (T032b, T087, T091, T106, T324, R30), of `mma.sync` on the B300 and the H200 (T017, T020, T058, T212, T263,
T298, T493, T945, mma-sync-edges) and of `mma.sync` on the A100 (L1091, L1205, T298, T493, T945). On the B300, the chain
of eight MMAs in Triton's Gluon blocked-matmul tutorial matched the model in all 1,114,112 output words of 272 launches,
and a chain of two MMAs was truncated after each instruction (T1458, ptxas 13.3.73).

Departure from PTX (stricter): D37. An element of D that a nonfinite value enters is any word of D's type, chosen
independently at each execution, even for equal operands. The value can enter as an operand in the element's row of A or
column of B, or as a running value, C first (`dot`); `mma.sync` and `tcgen05.mma` are treated alike. Any word includes
whatever PTX's arithmetic or the machine gives. PTX: S:34253–34277, S:43942–44200. These passages give the products and
the accumulation a precision, and give no rule for a NaN or an infinity. Basis: an overapproximation that needs no
analysis across lanes. The measured nonfinite outputs are among the words it allows: beside zero products, an infinite
`.f32` C stayed infinite and a NaN one became 0x7fffffff (T493, R30), and the A100 kept an overflow in the first half
through the finite products of the second (T017, T020).
-/

namespace Lachesis.Numerics

open FloatLib.Floats.Formats.BinaryInterchange
open Lachesis.Float (Fmt Term Mode f16 bf16 tf32 f32 e4m3)

/-! ## The measured function

`dot` computes one element of D from A's row, B's column and C's element in four steps; the architecture fixes their
parameters.

1. **Terms.** Each element is `±sig · 2^(exp − frac)`, where `exp` is MMA-Sim's raw exponent. A subnormal keeps its
   fraction at its format's minimum normal exponent (T212, T263, T298; mma-sync-edges probes 6–9). A product's
   significand is the product of the operands' significands, in [0, 4) of its leading place, and its exponent is the
   sum of theirs; renormalizing the product mispredicts 211,253 cells (T032b). A `.tf32` element is its 32-bit register
   with the low 13 bits ignored (mma-sync-edges probes 10–13).
2. **The window.** K splits into chunks of consecutive products, each covering `chunk` bytes of A's elements (at most
   K). The chunks are summed in order, and the running value (C first) enters each chunk's sum (MMA-Sim's
   `MMA_T_FDPA.dpa`). In a chunk, `E` is the largest raw exponent of a nonzero term, or D's floor (MMA-Sim's zero-term
   exponent) when that is larger. The floor is at most −127, since products of 2^-152 survive beside a zero C (T212,
   T263); no fixed test vector decides its exact value. Every term, the running value included, is truncated toward
   zero to a multiple of `2^(E − F)`, and the results are summed exactly (`fused`). On the B300, F is 25 bits: neither
   24 nor an exact sum fits (T324; mma-sync-edges probes 2–3). A subnormal C anchors at its format's minimum exponent
   (T298). Products that cancel within a chunk never overflow (T017, T020).
3. **Rounding.** Each chunk's sum is rounded into D's type: toward zero for `.f32` (T020), to nearest even for `.f16`
   (mma-sync-edges probes 0–5, T945). A magnitude beyond the format's largest finite value becomes an infinity (T017,
   T087, mma-sync-edges probe 4). A zero is +0, even from a negative sum (T058, T020, T324). The last chunk's result
   is D.
4. **Nonfinite values.** If a nonfinite value enters an element's sum, the element is any value of D's type (D37). The
   value can be an operand in A's row or B's column, or a running value: C, or on the A100 the first half's result.

**The architecture** fixes F, the chunk size and the floors, from MMA-Sim's table (`nv_ptx/sim.py:7–43`). Ampere has
F = 24 and 16-byte chunks (so 16-bit elements split K into halves), with floors −20 for an `.f16` D and −132 for an
`.f32` D. Hopper and Blackwell have F = 25 and 32-byte chunks (one chunk on every measured path), with floors −21 and
−133. On the A100 the two halves are joined through D's type, not through an `.f32` value, and products cancelling
across the halves overflow (L1091, T945; for an `.f16` D, T298's and T058's rows compared by counts rather than cell by
cell, L1205).
-/

/-- MMA-Sim's fused sum of the terms `ts`. The exponent `q` lies `F` bits below the largest raw exponent of a nonzero
term, or below `floor` when that is larger. Every term is truncated toward zero to a multiple of `2^q`, and the results
are summed exactly. The result `(s, q)` stands for `s · 2^q`. -/
def fused (F : Nat) (floor : Int) (ts : List Term) : Int × Int :=
  let q := ts.foldl (fun e t => if t.sig == 0 then e else max e t.exp) floor - F
  (ts.foldl (fun s t =>
    let sh := t.exp - t.frac - q
    s + if 0 ≤ sh then t.sig * 2 ^ sh.toNat else t.sig.tdiv (2 ^ (-sh).toNat)) 0, q)

/-- The two MMA instructions: `mma.sync` (S:34104–34316) and `tcgen05.mma` (S:43942–44200). -/
inductive Instr where
  | sync | tc
  deriving DecidableEq, Repr

/-- D's rounding mode, which its type fixes: to nearest even for `.f16`, toward zero for `.f32`. These are the only D
types `paths` measures; any other has no function (`Key.check`). -/
def mode (d : Fmt) : Mode := if d = f16 then .rn else .rz

/-- `s · 2^q` rounded into D's format `d` in its mode, by the model's one rounding function (`Float.Fmt.mag`). A
magnitude that rounds past the largest finite value is an infinity, whatever the mode (T017, T087, mma-sync-edges
probe 4). A zero is +0, even from a negative sum (T058, T020, T324). -/
def roundD (d : Fmt) (s q : Int) : Option Nat :=
  let b := if s = 0 then 0 else d.mag (mode d) (decide (s < 0)) false s.natAbs 1 q
  if b ≤ d.maxFin then some (if b = 0 then 0 else d.sign (decide (s < 0)) + b) else d.inf (decide (s < 0))

/-- What the architecture fixes, from MMA-Sim's table (`nv_ptx/sim.py:7–43`): the window's fraction bits `F`, the bytes
of A's elements one chunk takes, and the floor for each D type. The floor tells only `.f16` from the rest, since
`paths` measures no D type but `.f16` and `.f32`. -/
structure Arch where
  F : Nat
  chunk : Nat
  floor : Fmt → Int

/-- MMA-Sim's parameters for Ampere; `blackwell` holds those for Hopper and Blackwell. -/
def ampere : Arch := ⟨24, 16, fun d => if d = f16 then -20 else -132⟩
def blackwell : Arch := ⟨25, 32, fun d => if d = f16 then -21 else -133⟩

/-- What an MMA's arithmetic depends on: the instruction, the element formats of A, B, C and D (S:3433–3488), the
number of products per element (K), and the device's architecture (`Env.arch`). -/
structure Key where
  instr : Instr
  a : Fmt
  b : Fmt
  c : Fmt
  d : Fmt
  k : Nat
  arch : Nat
  deriving DecidableEq, Repr

/-- `mma.sync`'s path on `arch`: A's row and B's column each hold 256 bits, so K is 256 over the element width, and C
and D share the accumulator type (S:33078–33460). -/
def Key.sync (elt acc : Fmt) (arch : Nat) : Key :=
  { instr := .sync, a := elt, b := elt, c := acc, d := acc, k := 256 / elt.bits, arch }

/-- The measured paths, each with its architecture's parameters. `mma.sync` m16n8k16 and m16n8k8 were measured on the
B300 (103) and the H200 (90) (T017, T020, T058, T212, T263, T298, T493, T945, mma-sync-edges) and on the A100 (80)
(L1091, L1205). `tcgen05.mma` `kind::f16` (N from 16 to 256, `cta_group::1` and `::2`) and `kind::f8f6f4` with E4M3
were measured on the B300 (T032b, T087, T091, T106, T324, R30). The measured dense `tcgen05.mma` paths hold 256 bits of
A's row and of B's column (S:38714–38720, S:38744–38752, S:38886–38927, S:38934–38948). -/
def paths : List (Key × Arch) :=
  ([(f16, f32), (bf16, f32), (tf32, f32), (f16, f16)].flatMap fun (elt, acc) =>
    [(80, ampere), (90, blackwell), (103, blackwell)].map fun (arch, p) => (Key.sync elt acc arch, p)) ++
  [f16, bf16, e4m3].map fun elt =>
    ({ instr := .tc, a := elt, b := elt, c := f32, d := f32, k := 256 / elt.bits, arch := 103 }, blackwell)

/-- One chunk: the running value `c` (its bits) and the chunk's products `ps`, fused in the window and rounded into D's
type. Any value (`none`) when the running value is nonfinite. -/
def addChunk (d : Fmt) (F : Nat) (floor : Int) (c : Nat) (ps : List Term) : Option Nat := do
  let (s, q) := fused F floor ((← d.decode c) :: ps)
  roundD d s q

theorem operand_length {k : Nat} {elem : Nat → Nat} : ((List.range k).map elem).length = k :=
  (List.length_map elem).trans List.length_range

/-- D's element under parameters `p`, from A's row and B's column (K elements each, paired in order, S:34188–34189,
S:44111–44114) and C's element's bits (+0 without accumulation, as R30's predicate-clear row shows). The chunks are
summed in order, starting from C. Any value (`none`) when a nonfinite value enters (D37). -/
def dot (x : Key) (p : Arch) (a b : { xs : List Nat // xs.length = x.k }) (c : Nat) : Option Nat := do
  let n := 8 * p.chunk / x.a.bits
  let ps ← (a.val.zip b.val).mapM fun (u, v) => do pure ((← x.a.decode u).mul (← x.b.decode v))
  ((List.range ((x.k + n - 1) / n)).map fun i => (ps.drop (i * n)).take n).foldlM (addChunk x.d p.F (p.floor x.d)) c

/-- A measured path gives D's element with its architecture's parameters (`dot`); a path the records leave open has no
function (D15). -/
def Key.check (x : Key) : Except String ((a b : { xs : List Nat // xs.length = x.k }) → Nat → Option Nat) :=
  match paths.lookup x with
  | some p => pure (dot x p)
  | none => throw s!"mma numerics: unmeasured path {(repr x).pretty 1000}"

end Lachesis.Numerics
