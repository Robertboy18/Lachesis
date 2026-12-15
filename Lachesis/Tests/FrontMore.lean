import Tests.FrontForms
import Tools.Runner

/-!
# Front-end readings production kernels need

Each reading a check adds, decided on kernel texts and litmus programs on both sides: what it reads, compared with
the program it means, the values it gives (`Runner.summary`: the faults found and whether the outcome is admitted), and
the neighbours it still does not read.

* **`call` to a CUDA runtime function** (D-RT, `Front.runtime`): `vprintf` no line, `__assertfail` a `trap`; their
  `.extern .func` prototypes read and dropped; any other callee or `.func` refused by name.
* **`brkpt`** (S:46281–46299): a `trap`.
* **`%envreg<32>`** (S:47557–47585): any 32-bit value (`varying`).
* **`isspacep`** (S:19469–19493): `.local`, `.shared{::cta}`, `.shared::cluster` the windows `genericWindow` gives, in a
  cluster of `x`, `y` and `z` too (`isspacep_blocks`);
  `.global`, `.param`, `.const` and a `.u32` address refused by name.
* **`min`/`max` `.xorsign.abs`** (S:12544–12551, S:14305–14353): the pick of absolute values, its sign the sources'
  sign bits' xor; with `.NaN` refused by name.
* **`cvt.{rni,rzi,rmi,rpi}` between floating-point types of one size** (S:19974–19994): refused by name (the float
  layer computes no rounding to an integral value).
-/

open Lachesis Lachesis.PTX Lachesis.Front Lachesis.PTX.FormProbes Runner

namespace Lachesis.PTX.MoreProbes

/-! ## `call` to a CUDA runtime function, and its prototypes -/

/-- The runtime's prototypes as nvcc emits them (in PyTorch's TMA scatter-add kernel and, for `vprintf`, a CuTe kernel,
among the kernels studied). -/
def protos : String :=
  ".extern .func  (.param .b32 func_retval0) vprintf\n(\n  .param .b64 vprintf_param_0,\n  .param .b64 vprintf_param_1\n)\n;\n" ++
  ".extern .func __assertfail\n(\n  .param .b64 __assertfail_param_0,\n  .param .b64 __assertfail_param_1,\n" ++
  "  .param .b32 __assertfail_param_2,\n  .param .b64 __assertfail_param_3,\n  .param .b64 __assertfail_param_4\n)\n;\n"

/-- A module with the prototypes, running `body`. -/
def pkern (body : String) : String := head ++ protos ++ entry body

/-- A `vprintf` call block as nvcc emits it, the call line `call`. -/
def printBlock (call : String) : String :=
  "  {\n  .param .b64 param0;\n  .param .b64 param1;\n  .param .b32 retval0;\n  st.param.b64 [param1], %rd1;\n" ++
  "  st.param.b64 [param0], %rd1;\n" ++ call ++ "  }\n  add.u32 %r1, %r1, 1;\n"

/-- An `__assertfail` call block, the call line `call`. -/
def assertBlock (call : String) : String :=
  "  {\n  .param .b64 param0;\n  .param .b64 param1;\n  .param .b32 param2;\n  .param .b64 param3;\n  .param .b64 param4;\n" ++
  "  st.param.b64 [param0], %rd1;\n  st.param.b64 [param1], %rd1;\n  st.param.b32 [param2], 15;\n" ++
  "  st.param.b64 [param3], %rd1;\n  st.param.b64 [param4], 1;\n" ++ call ++ "  }\n"

-- the prototypes alone are read and dropped: the module's code is the one without them
#guard verdict (pkern "") == "read"
#guard kcode (pkern "") == kcode (kern "")
-- `vprintf` is no line: the block's code is the block's without the call
#guard verdict (pkern (printBlock "  call.uni (retval0), vprintf, (param0, param1);\n")) == "read"
#guard kcode (pkern (printBlock "  call.uni (retval0), vprintf, (param0, param1);\n")) == kcode (pkern (printBlock ""))
#guard kcode (pkern (printBlock "  call (retval0), vprintf, (param0, param1);\n")) == kcode (pkern (printBlock ""))
-- `__assertfail` is `trap`, unguarded and guarded
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, param3, param4);\n")) == "read"
#guard kcode (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, param3, param4);\n")) ==
  kcode (pkern (assertBlock "  trap;\n"))
#guard kcode (pkern ("  setp.eq.u32 %p1, %r1, 0;\n" ++ assertBlock "  @%p1 call.uni __assertfail, (param0, param1, param2, param3, param4);\n")) ==
  kcode (pkern ("  setp.eq.u32 %p1, %r1, 0;\n" ++ assertBlock "  @%p1 trap;\n"))
-- a guarded `vprintf` lowers to no line, its guard read by none: refused (`readStmt`)
#guard verdict (pkern ("  setp.eq.u32 %p1, %r1, 0;\n" ++ printBlock "  @%p1 call.uni (retval0), vprintf, (param0, param1);\n")) == "refused"
-- any other callee, a direct one or an indirect call's register, refused by name; so is any other prototype or `.func`
#guard verdict (pkern "  call.uni f, (%rd1);\n") == "refused"
#guard verdict (pkern (printBlock "  call.uni (retval0), %rd1, (param0, param1), proto;\n")) == "refused"
#guard verdict (head ++ ".extern .func  (.param .b64 r) malloc\n(\n  .param .b64 n\n)\n;\n" ++ entry "") == "refused"
#guard verdict (head ++ ".visible .func vprintf()\n{\n  ret;\n}\n" ++ entry "") == "refused"
#guard verdict (head ++ ".extern .func vprintf (.param .b64 a, .param .b64 b)\n" ++ entry "") == "fail"
-- a call's argument (`Bind.arg`) is written only by `st.param`, as no line: read back, its address taken, or a kernel
-- parameter written, refused by name; a guarded `st.param` (S:18340–18341) lowers to no line, refused
#guard verdict (pkern "  {\n  .param .b32 retval0;\n  ld.param.b32 %r1, [retval0];\n  }\n") == "refused"
#guard verdict (pkern "  {\n  .param .b64 param0;\n  mov.u64 %rd2, param0;\n  }\n") == "refused"
#guard verdict (pkern "  st.param.b64 [p], %rd1;\n") == "refused"
#guard verdict (pkern "  {\n  .param .b64 param0;\n  setp.eq.u32 %p1, %r1, 0;\n  @%p1 st.param.b64 [param0], %rd1;\n  }\n") == "refused"
#guard kcode (pkern "  {\n  .param .align 8 .b8 param0[16];\n  st.param::func.v2.b64 [param0+8], {%rd1, %rd2};\n  }\n") == kcode (kern "")
-- a runtime callee with an operand after its argument list (an indirect call's table) is not read
#guard verdict (pkern (printBlock "  call.uni (retval0), vprintf, (param0, param1), proto;\n")) == "fail"
-- a register or another variable as the return or an argument (S:26466–26467) refused by name: a register's value
-- would be dropped; a literal or an undeclared name not covered
#guard verdict (pkern (printBlock "  call.uni (%r1), vprintf, (param0, param1);\n")) == "refused"
#guard verdict (pkern (printBlock "  call.uni (retval0), vprintf, (%rd1, param1);\n")) == "refused"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, 15, param3, param4);\n")) == "fail"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, p, param4);\n")) == "refused"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, tile, param4);\n")) == "refused"
#guard verdict (pkern (assertBlock "  call.uni __assertfail, (param0, param1, param2, nosuch, param4);\n")) == "fail"

/-- A failed `assert` in a litmus program: the run reaching `__assertfail` is undefined (`Instr.trap`), the one
branching around it clean (`litmus/operands/assertfail-*`). -/
def assertLitmus (flag : Nat) : String :=
  s!"name assert\nexpect bad\nblock 1\ndecl .global .u32 x = {flag};\ndecl .global .u32 y;\nthread 0 0\n" ++
  "  ld.global.u32 %r0, [x];\n  setp.ne.u32 %p0, %r0, 0;\n  @%p0 bra OK;\n" ++
  "  {\n  .param .b32 param0;\n  st.param.b32 [param0], %r0;\n  call.uni __assertfail, (param0);\n  }\n" ++
  "  OK:\n  st.global.u32 [y], 1;\nfinal y = 1\n"

/-- Reached, the trap makes the program undefined (which admits every outcome, `Runner.verdictOfFound`); branched
around, clean. Wrong readings separated: `__assertfail` as no line (no fault); as `exit` (no fault, the store not
admitted). -/
theorem assert_reached_bad : summary (assertLitmus 0) = some (["undefined"], true) ∧
    summary (assertLitmus 1) = some ([], true) := by native_decide

/-! ## `brkpt` -/

#guard verdict (kern "  brkpt;\n") == "read"
#guard kcode (kern "  brkpt;\n") == kcode (kern "  trap;\n")
#guard kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 brkpt;\n") == kcode (kern "  setp.eq.u32 %p1, %r1, 0;\n  @%p1 trap;\n")
#guard verdict (kern "  brkpt %r1;\n") == "fail"
#guard verdict (kern "  brkpt.uni;\n") == "fail"

/-! ## `%envreg<32>` -/

-- any 32-bit value, as the counters `varying` lists (no source read)
#guard kins (kern "  mov.u32 %r1, %envreg0;\n") |>.any (· matches .havoc 32 _ [])
#guard kins (kern "  mov.b32 %r1, %envreg31;\n") |>.any (· matches .havoc 32 _ [])
#guard verdict (kern "  mov.u32 %r1, %envreg32;\n") == "fail"
#guard verdict (kern "  mov.u64 %rd1, %envreg1;\n") == "fail"
#guard verdict (kern "  add.u32 %r1, %envreg1, 1;\n") == "fail"
-- a declaration naming one is refused (`Decl.of`)
#guard verdict (kern "  .reg .b32 %envreg3;\n") == "refused"

/-! ## `isspacep` -/

/-- Thread 0 asks `isspacep.space` of the generic address `a` (a line computing it into `%rd2`) and stores the answer to
`out`; the outcome `out = v`. -/
def spaceP (space a : String) (v : Nat) : String :=
  "name isspacep\nexpect allowed\nblock 1\ndecl .global .u32 out;\ndecl .shared .u32 tile;\nthread 0 0\n" ++ a ++
  s!"  isspacep.{space} %p1, %rd2;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = {v}\n"

def localAddr (k : Nat) : String := s!"  mov.u64 %rd2, {localGeneric + k};\n"
def globalAddr : String := "  mov.u64 %rd2, out;\n"
def sharedAddr : String := "  mov.u64 %rd1, tile;\n  cvta.shared.u64 %rd2, %rd1;\n"

/-- `.local`: an address in `[localGeneric, localGeneric + slotSpace)` yes, its ends' neighbours and a
global's no; `.shared::cta` and `.shared::cluster`: the CTA's own `cvta.shared` address yes, a global or local one no.
Wrong readings separated: `.local` true of every generic address past the shared window (`localGeneric +
slotSpace`), or false of one inside it; a shared space true of a global address. -/
theorem isspacep_values :
    ([((spaceP "local" (localAddr 8) 1), ([], true)),
     ((spaceP "local" (localAddr (slotSpace - 1)) 1), ([], true)),
     ((spaceP "local" (localAddr slotSpace) 0), ([], true)),
     ((spaceP "local" "  mov.u64 %rd2, 17592186044415;\n" 0), ([], true)),
     ((spaceP "local" globalAddr 0), ([], true)),
     ((spaceP "local" globalAddr 1), ([], false)),
     ((spaceP "local" sharedAddr 0), ([], true)),
     ((spaceP "shared::cta" sharedAddr 1), ([], true)),
     ((spaceP "shared" sharedAddr 1), ([], true)),
     ((spaceP "shared::cluster" sharedAddr 1), ([], true)),
     ((spaceP "shared::cta" globalAddr 0), ([], true)),
     ((spaceP "shared::cluster" (localAddr 8) 0), ([], true))] : List (String × List String × Bool)).all
      (fun (t, v) => summary t == some v) = true := by native_decide

/-- In a cluster of two, CTA 1 asks `isspacep.space` of the generic address `a` computes into `%rd2`. -/
def clusterP (space a : String) (v : Nat) : String :=
  "name isspacep cluster\nexpect allowed\ngrid 2\ncluster 2\ndecl .global .u32 out;\nlocal .shared .u32 tile;\nthread 1 0\n" ++
  a ++ s!"  isspacep.{space} %p1, %rd2;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = {v}\n"

/-- Rank 0's `tile` (`mapa`, generic by `cvta`). -/
def rank0 : String := "  mov.u64 %rd1, tile;\n  mapa.shared::cluster.u64 %rd3, %rd1, 0;\n  cvta.shared::cluster.u64 %rd2, %rd3;\n"

/-- The generic address `k` bytes past the cluster's shared window's start. -/
def clusterAddr (k : Nat) : String := s!"  mov.u64 %rd2, {sharedGeneric + k};\n"

/-- Rank 0's `tile`: `.shared::cluster` yes, `.shared::cta` and `.shared` (`::cta`, S:19487) no (S:19491–19493); the
cluster's window ends after its two CTAs' windows, D-BASE's: its last word yes, the next no. Wrong readings separated:
`.shared::cta` the cluster's whole window; `.shared::cluster` wider than D-BASE's window. -/
theorem isspacep_cluster :
    ([(clusterP "shared::cluster" rank0 1, ([], true)), (clusterP "shared::cta" rank0 0, ([], true)),
      (clusterP "shared::cta" rank0 1, ([], false)), (clusterP "shared" rank0 0, ([], true)),
      (clusterP "shared::cluster" (clusterAddr (2 * PTX.ctaSharedWindow - 4)) 1, ([], true)),
      (clusterP "shared::cluster" (clusterAddr (2 * PTX.ctaSharedWindow)) 0, ([], true))] :
      List (String × List String × Bool)).all (fun (t, v) => summary t == some v) = true := by native_decide

/-- In a 2×2 grid of one 2×2 cluster, CTA 3, at `(1, 1)` and of rank 3, asks `isspacep.space` of the generic address
`a` computes into `%rd2`. -/
def blockP (space a : String) (v : Nat) : String :=
  "name isspacep 2x2\nexpect allowed\ngrid 2 2 1\ncluster 2 2 1\ndecl .global .u32 out;\nlocal .shared .u32 tile;\n" ++
  "thread 3 0\n" ++ a ++
  s!"  isspacep.{space} %p1, %rd2;\n  selp.u32 %r1, 1, 0, %p1;\n  st.global.u32 [out], %r1;\nfinal out = {v}\n"

/-- Rank `r`'s `tile` (`mapa`, generic by `cvta`). -/
def rankAddr (r : Nat) : String :=
  s!"  mov.u64 %rd1, tile;\n  mapa.shared::cluster.u64 %rd3, %rd1, {r};\n  cvta.shared::cluster.u64 %rd2, %rd3;\n"

/-- **Where the branches meet: `isspacep` in a cluster of `x`, `y` and `z`** (`Clusters`, `isspacep`). For CTA 3 of a 2×2 cluster, rank 2's and rank 1's `tile` are `.shared::cluster`, not `.shared::cta`; its
own, by `mapa` or `cvta.shared`, is `.shared::cta`; the cluster's window is its four CTAs' windows: its last word yes,
the next no. Wrong readings separated: the CTA's window at its `x` index (1, where rank 1's `tile` would be its own);
the cluster's window its `x` extent's (2 CTAs, which would leave the last word out). -/
theorem isspacep_blocks :
    ([(blockP "shared::cluster" (rankAddr 2) 1, ([], true)), (blockP "shared::cta" (rankAddr 2) 0, ([], true)),
      (blockP "shared::cta" (rankAddr 1) 0, ([], true)), (blockP "shared::cta" (rankAddr 1) 1, ([], false)),
      (blockP "shared::cta" (rankAddr 3) 1, ([], true)), (blockP "shared::cta" sharedAddr 1, ([], true)),
      (blockP "shared::cluster" (clusterAddr (4 * PTX.ctaSharedWindow - 4)) 1, ([], true)),
      (blockP "shared::cluster" (clusterAddr (4 * PTX.ctaSharedWindow - 4)) 0, ([], false)),
      (blockP "shared::cluster" (clusterAddr (4 * PTX.ctaSharedWindow)) 0, ([], true))] :
      List (String × List String × Bool)).all (fun (t, v) => summary t == some v) = true := by native_decide

-- `localGeneric - 1` is the address the fourth case names
#guard localGeneric - 1 = 17592186044415
-- `.const`, whose window the front end does not place, so `.global`, and `.param{::entry}`, refused by name; a space
-- twice, or none, not read
#guard verdict (kern "  isspacep.global %p1, %rd1;\n") == "refused"
#guard verdict (kern "  isspacep.param %p1, %rd1;\n") == "refused"
#guard verdict (kern "  isspacep.param::entry %p1, %rd1;\n") == "refused"
#guard verdict (kern "  isspacep.const %p1, %rd1;\n") == "refused"
#guard verdict (kern "  isspacep.local.shared %p1, %rd1;\n") == "fail"
#guard verdict (kern "  isspacep %p1, %rd1;\n") == "fail"
-- a 32-bit address register, PTX's `.u32` source (S:19476–19477), in the 64-bit modules the front end reads (S:48416–48426),
-- refused by name; a 16-bit one refused as a register of another kind (`regNamed`), as at every operand but `ld`'s,
-- `st`'s and `cvt`'s
#guard (kcode (kern "  isspacep.local %p1, %r1;\n")).startsWith "refused: isspacep of a .u32 address"
#guard (kcode (kern "  isspacep.local %p1, %h1;\n")).startsWith "refused: %h1: a register of another kind"
-- a literal or a variable as the address, not covered
#guard verdict (kern "  isspacep.local %p1, 17592186044416;\n") == "fail"
#guard verdict (kern "  isspacep.shared %p1, tile;\n") == "fail"

/-! ## `min`/`max` `.xorsign.abs` -/

/-- Thread 0 computes `op.type a, b` (two 32-bit patterns) into `out`; the outcome `out = v`. -/
def xs (op : String) (a b v : Nat) : String :=
  s!"name xorsign\nexpect allowed\nblock 1\ndecl .global .u32 out;\nthread 0 0\n  mov.b32 %r1, {a};\n  mov.b32 %r2, {b};\n" ++
  s!"  {op} %r3, %r1, %r2;\n  st.global.u32 [out], %r3;\nfinal out = {v}\n"

/-- `.f32`: `max.xorsign.abs(-5, 3)` is -5, `(-5, -3)` +5, `min.xorsign.abs(-5, 3)` -3. `.bf16x2`, each half:
`(2, -3)` gives -3 and `(-1, 1)` -1; `.f16x2` with `.ftz` alike. (A NaN source's `abs` is an open value, which the
checker tries over the written values only; the NaN cases are decided on the computations below.) Wrong readings separated: no `.abs` (`(-5, 3)` gives
-3), the first source's sign (`(-5, -3)` gives -5), the sign not set (+5 for `(-5, 3)`), the halves' signs crossed. -/
theorem xorsign_values :
    ([((xs "max.xorsign.abs.f32" 0xC0A00000 0x40400000 0xC0A00000), ([], true)),
     ((xs "max.xorsign.abs.f32" 0xC0A00000 0x40400000 0xC0400000), ([], false)),
     ((xs "max.xorsign.abs.f32" 0xC0A00000 0xC0400000 0x40A00000), ([], true)),
     ((xs "max.xorsign.abs.f32" 0xC0A00000 0xC0400000 0xC0A00000), ([], false)),
     ((xs "min.xorsign.abs.f32" 0xC0A00000 0x40400000 0xC0400000), ([], true)),
     ((xs "max.xorsign.abs.bf16x2" 0xBF804000 0x3F80C040 0xBF80C040), ([], true)),
     ((xs "max.xorsign.abs.bf16x2" 0xBF804000 0x3F80C040 0x3F804040), ([], false)),
     ((xs "max.ftz.xorsign.abs.f16x2" 0xBC004000 0x3C00C200 0xBC00C200), ([], true))] : List (String × List String × Bool)).all
      (fun (t, v) => summary t == some v) = true := by native_decide

-- a NaN source gives way: the pick reads no NaN's payload, so whatever NaN the `abs` line leaves, the pick gives the
-- other's magnitude, then signed by the xor
#guard [0x7FC00000, 0x7F800001, 0xFFFFFFFF].all fun n =>
  AluOp.apply (.flt (.pick true false 2) Float.f32 1 .rn false false) [n, 0x40400000] == 0x40400000
-- two NaNs pick any NaN (`AluOp.unspec`), a set the sign flip maps to itself: a NaN word and its flipped twin both admitted
#guard ((AluOp.flt (.pick true false 2) Float.f32 1 .rn false false).unspec [0x7FC00000, 0xFFC00001]).any fun ok =>
  ok 0x7FC00000 && ok 0xFFC00000 && ok 0x7F800001 && ok 0xFF800001 && !ok 0x40400000
-- `.xorsign` needs `.abs` (S:12548); with `.NaN` refused by name; not on `.f64`, nor of three sources
#guard verdict (kern "  max.xorsign.f32 %f1, %f2, %f3;\n") == "fail"
#guard verdict (kern "  max.NaN.xorsign.abs.f32 %f1, %f2, %f3;\n") == "refused"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  max.xorsign.abs.f64 %fd1, %fd2, %fd3;\n") == "fail"
#guard verdict (kern "  .reg .f64 %fd<4>;\n  max.xorsign.f64 %fd1, %fd2, %fd3;\n") == "fail"
#guard verdict (kern "  max.xorsign.abs.f32 %f1, %f2, %f3, %f0;\n") == "fail"
#guard verdict (kern "  max.ftz.xorsign.abs.bf16x2 %r1, %r2, %r3;\n") == "fail"

/-! ## `cvt` rounding to an integral value -/

#guard verdict (kern "  cvt.rni.f32.f32 %f1, %f2;\n") == "refused"
#guard verdict (kern "  cvt.rzi.f32.f32 %f1, %f2;\n") == "refused"
#guard verdict (kern "  cvt.rmi.f32.f32 %f1, %f2;\n") == "refused"
#guard verdict (kern "  cvt.rpi.ftz.f32.f32 %f1, %f2;\n") == "refused"
#guard verdict (kern "  .reg .f64 %fd<2>;\n  cvt.rni.f64.f64 %fd1, %fd0;\n") == "refused"
-- to an integer, still any value (D-FL); to a float from another size or from an integer, illegal (S:19974–19976): not
-- read
#guard verdict (kern "  cvt.rzi.s32.f32 %r1, %f2;\n") == "read"
#guard verdict (kern "  cvt.rni.f16.f32 %h1, %f2;\n") == "fail"
#guard verdict (kern "  cvt.rni.f32.s32 %f1, %r2;\n") == "fail"

end Lachesis.PTX.MoreProbes

#print axioms Lachesis.PTX.MoreProbes.assert_reached_bad
#print axioms Lachesis.PTX.MoreProbes.isspacep_values
#print axioms Lachesis.PTX.MoreProbes.isspacep_cluster
#print axioms Lachesis.PTX.MoreProbes.isspacep_blocks
#print axioms Lachesis.PTX.MoreProbes.xorsign_values
