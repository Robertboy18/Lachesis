import Front.Prog

/-!
# The loop pass on small bodies (decided programs)

Each body is wrapped in a minimal module and decoded by the front end; a recognized loop is one instruction of its code
(`Instr.waitLoop`, `spin`, `casSpin`, `Front.loopAt`), after the lines that run once before it. `loops` gives each
loop's kind, its position in the code (the lines hoisted before it counted) and whether it repeats on a true predicate,
or the front end's message.
-/

namespace Lachesis.Tests.FrontLoop
open Lachesis Lachesis.Front

/-- `body` as the one entry of a minimal module. -/
def wrap (body : String) : String :=
  ".version 8.0\n.target sm_90\n.address_size 64\n\n.visible .entry k()\n{\n" ++ body ++ "\n}\n"

/-- The loops of `body`'s code: kind, position and whether it repeats on true; or the front end's message. -/
def loops (body : String) : Except String (List (String × Nat × Bool)) := do
  let d ← decodeKernelText (wrap body)
  pure ((d.body.zipIdx).filterMap fun
    | ((_, .waitLoop _ _ _ _ _ _ _ _ rep _), n) => some ("wait", n, rep)
    | ((_, .spin _ _ _ _ _ _ _ _ _ rep), n) => some ("spin", n, rep)
    | ((_, .casSpin _ _ _ _ _ _ _ _ _ _ rep), n) => some ("cas", n, rep)
    | _ => none)

/-- The front end's message on `body`, or `""` where it reads it. -/
def msg (body : String) : String := match loops body with
  | .error e => e
  | .ok _ => ""

/-- The message for a polled read whose exit is not one `setp` of the value read (`Front.loopAt`). -/
def oneSetp : String :=
  "refused: a polling loop whose exit is other than one setp of the value read against another operand (`Cond.cmp`)"

/-! ## Recognized -/

/-- Shape A, `@!p bra L`, with register lines before the query computing its operands, the query and branch inside an
inline-assembly block (as in PyTorch's TMA scatter-add kernel, among the kernels studied): repeats on false. -/
def waitA := "
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
mov.u32 %r1, 0;
$L__BB0_13:
cvta.to.shared::cta.u64 %rd2, %rd1;
and.b32 %r2, %r1, 1;
{
.reg .pred p;
mbarrier.try_wait.parity.shared::cta.b64 p, [%rd2], %r2;
@!p bra $L__BB0_13;
}
ret;"

#guard (loops waitA).toOption == some [("wait", 7, false)]

/-- Shape A, `@p bra L`, crossing an inline-assembly block's braces: the query and a line inside, a line and the
branch after (as in a toy mbarrier ring among the kernels studied): repeats on true. -/
def waitBraces := "
.reg .pred %p<8>;
.reg .b32 %r<64>;
mov.u32 %r18, 0;
mov.u32 %r16, 0;
$L__BB0_12:
{
 .reg .pred P_OUT;
mbarrier.try_wait.parity.shared::cta.b64 P_OUT, [%r18], %r16;
selp.b32 %r63, 1, 0, P_OUT;
}
setp.eq.s32 %p7, %r63, 0;
@%p7 bra $L__BB0_12;
ret;"

#guard (loops waitBraces).toOption == some [("wait", 2, true)]

/-- The exit compares with `%r62`, written before the loop. It has the same polarity as `waitBraces`. -/
def waitInvariant := waitBraces.replace "$L__BB0_12:\n" "mov.u32 %r62, 0;\n$L__BB0_12:\n"
  |>.replace "%r63, 0;" "%r63, %r62;"

#guard (loops waitInvariant).toOption == some [("wait", 3, true)]
-- Reading a register the loop overwrites after the comparison still carries a value to the next iteration.
#guard (loops (waitInvariant.replace "@%p7 bra" "mov.u32 %r62, 1;\n@%p7 bra")).toOption == some []
-- Overwriting the query's address would make attempts read different locations.
#guard (loops (waitInvariant.replace "@%p7 bra" "mov.u32 %r18, 8;\n@%p7 bra")).toOption == some []

/-- Step the register prologue, then report whether the decoded wait has a step and whether it emits an acquire. -/
private def waitAttempt (body : String) (choices : List Nat) : Option (Option Bool) := do
  let d ← (decodeKernelText (wrap body)).toOption
  let env := { noLaunch with locate := fun _ _ _ => some () }
  let (pre, rest) := d.body.splitAt choices.length
  let s ← (pre.zip choices).foldlM (fun s (line, n) => match line with
    | (none, .alu op dst xs) => (Instr.step env s (.alu op dst xs) n).map (·.2)
    | _ => none) env.start
  match rest with
  | (none, .waitLoop o sc d a ph par lines p pos hint) :: _ =>
    return (Instr.step env s (.waitLoop o sc d a ph par lines p pos hint) (.leftover, .leftover)).map fun (out, _) =>
      (out.own matches [_, [.acc ⟨_, .read (.strong .acquire .cta) (.wait _) _⟩]])
  | _ => none

/-- The same wait premise is decided at the step for a literal and for a register. -/
theorem wait_polarity_from_operands :
    waitAttempt waitBraces [0, 0] = some (some true) ∧
    waitAttempt waitInvariant [0, 0, 0] = some (some true) ∧
    waitAttempt (waitBraces.replace "%r63, 0;" "%r63, 1;") [0, 0] = some none ∧
    waitAttempt (waitInvariant.replace "mov.u32 %r62, 0;" "mov.u32 %r62, 1;") [0, 0, 1] = some none := by
  native_decide

#print axioms wait_polarity_from_operands

/-- Shape B, CUTLASS's `@P1 bra DONE; bra LAB_WAIT; DONE:` (in its Blackwell GEMM, among the kernels studied), twice,
each block declaring its own labels: repeats on false. -/
def waitB := "
.reg .b32 %r<8>;
mov.b32 %r2, 0;
mov.b32 %r3, 0;
mov.b32 %r4, 10000000;
{
.reg .pred P1;
LAB_WAIT:
mbarrier.try_wait.parity.shared::cta.b64 P1, [%r2], %r3, %r4;
@P1 bra DONE;
bra LAB_WAIT;
DONE:
}
{
.reg .pred P1;
LAB_WAIT:
mbarrier.try_wait.parity.shared::cta.b64 P1, [%r2], %r3, %r4;
@P1 bra DONE;
bra LAB_WAIT;
DONE:
}
ret;"

#guard (loops waitB).toOption == some [("wait", 3, false), ("wait", 4, false)]

/-- Shape B with the exit on false, `@!P1 bra DONE; bra LAB_WAIT; DONE:`: repeats on true. -/
def waitBNeg := "
.reg .b32 %r<8>;
mov.b32 %r2, 0;
mov.b32 %r3, 0;
{
.reg .pred P1;
LAB_WAIT:
mbarrier.test_wait.parity.shared::cta.b64 P1, [%r2], %r3;
@!P1 bra DONE;
bra LAB_WAIT;
DONE:
}
ret;"

#guard (loops waitBNeg).toOption == some [("wait", 2, true)]
#guard waitAttempt waitBNeg [0, 0] == some none

/-- A spin on `ld.acquire.gpu` compared with a register written before the loop (as in Marlin's GEMM kernel, among the
kernels studied). -/
def spinMarlin := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u32 %r2, 7;
mov.u64 %rd1, 0;
$L__BB2_43:
ld.acquire.gpu.global.b32 %r1, [%rd1];
setp.ne.s32 %p1, %r1, %r2;
@%p1 bra $L__BB2_43;
ret;"

#guard (loops spinMarlin).toOption == some [("spin", 2, true)]

-- a line after a polled load computing alike in every iteration is `early` (as in CUTLASS's SM100 stream-K GEMM, among
-- the kernels studied)
#guard (loops (spinMarlin.replace "setp.ne" "mov.u32 %r2, 7;\nsetp.ne")).toOption == some [("spin", 3, true)]

/-- A compare-and-swap loop whose comparand and new value are immediates. -/
def casLoop := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
L:
atom.acquire.gpu.global.cas.b32 %r1, [%rd1], 0, 1;
setp.ne.s32 %p1, %r1, 0;
@%p1 bra L;
ret;"

#guard (loops casLoop).toOption == some [("cas", 1, true)]

/-- A line reading a register the loop writes nowhere is no carry (the control for `carried`). -/
def uncarried := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u32 %r1, 0;
mov.u64 %rd1, 0;
L:
add.s32 %r2, %r1, 1;
ld.acquire.gpu.global.b32 %r3, [%rd1];
setp.ne.s32 %p1, %r2, %r3;
@%p1 bra L;
ret;"

#guard msg uncarried == oneSetp
#guard (loops (uncarried.replace "%r2, %r3;" "%r3, %r2;")).toOption == some [("spin", 3, true)]

/-! ## Not recognized -/

/-- `uncarried` with `%r1` written later in the body: the first line reads the previous iteration's `%r1`. -/
def carried := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u32 %r1, 0;
mov.u64 %rd1, 0;
L:
add.s32 %r2, %r1, 1;
ld.acquire.gpu.global.b32 %r3, [%rd1];
mov.b32 %r1, %r3;
setp.ne.s32 %p1, %r2, %r3;
@%p1 bra L;
ret;"

#guard (loops carried).toOption == some []

/-- The usual compare-and-swap loop, its comparand the previous attempt's result: carried through the polled
instruction's operand. -/
def casCarried := "
.reg .pred %p<4>;
.reg .b32 %r<8>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
mov.u32 %r2, 0;
L:
add.s32 %r3, %r2, 1;
atom.global.cas.b32 %r1, [%rd1], %r2, %r3;
setp.ne.s32 %p1, %r1, %r2;
mov.b32 %r2, %r1;
@%p1 bra L;
ret;"

#guard (loops casCarried).toOption == some []

/-- A label inside the body: a branch could enter the loop mid-way. -/
def labelInside := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u32 %r2, 7;
mov.u64 %rd1, 0;
L:
ld.acquire.gpu.global.b32 %r1, [%rd1];
M:
setp.ne.s32 %p1, %r1, %r2;
@%p1 bra L;
ret;"

#guard (loops labelInside).toOption == some []

/-- A `.branchtargets` declaration inside the body names a jump table, not a control-flow pc label (S:48777–48784), so
the loop has no entry inside it and stays recognized. -/
def targetsInside := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u32 %r2, 7;
mov.u64 %rd1, 0;
L:
ld.acquire.gpu.global.b32 %r1, [%rd1];
T: .branchtargets L;
setp.ne.s32 %p1, %r1, %r2;
@%p1 bra L;
ret;"

#guard (loops targetsInside).toOption == some [("spin", 2, true)]

/-- The branch's predicate is written before the loop, not by the iteration. -/
def predOutside := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u32 %r2, 7;
mov.u64 %rd1, 0;
setp.ne.s32 %p1, %r2, 0;
L:
ld.relaxed.gpu.global.b32 %r1, [%rd1];
@%p1 bra L;
ret;"

#guard (loops predOutside).toOption == some []

/-- A guarded polled instruction, and a guarded line. -/
def guardedPoll := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
setp.ne.s32 %p2, %r2, 0;
L:
@%p2 ld.acquire.gpu.global.b32 %r1, [%rd1];
setp.ne.s32 %p1, %r1, 0;
@%p1 bra L;
ret;"

#guard (loops guardedPoll).toOption == some []

def guardedLine := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
setp.ne.s32 %p2, %r2, 0;
L:
ld.acquire.gpu.global.b32 %r1, [%rd1];
@%p2 add.s32 %r1, %r1, 1;
setp.ne.s32 %p1, %r1, 0;
@%p1 bra L;
ret;"

#guard (loops guardedLine).toOption == some []

/-- Not polled instructions: `ld.global.nc`, a vector `ld`, an `atom.add`. -/
def ldNc := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
L:
ld.global.nc.u32 %r1, [%rd1];
setp.ne.s32 %p1, %r1, 0;
@%p1 bra L;
ret;"

#guard (loops ldNc).toOption == some []

def ldVec := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
L:
ld.relaxed.gpu.global.v2.u32 {%r1, %r2}, [%rd1];
setp.ne.s32 %p1, %r1, 0;
@%p1 bra L;
ret;"

#guard (loops ldVec).toOption == some []

def atomAdd := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
L:
atom.global.add.u32 %r1, [%rd1], 1;
setp.ne.s32 %p1, %r1, 0;
@%p1 bra L;
ret;"

#guard (loops atomAdd).toOption == some []

/-- A memory instruction between the polled instruction and the branch is not a line. -/
def storeInside := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
mov.u64 %rd2, 0;
L:
ld.acquire.gpu.global.b32 %r1, [%rd1];
st.global.u32 [%rd2], %r1;
setp.ne.s32 %p1, %r1, 0;
@%p1 bra L;
ret;"

#guard (loops storeInside).toOption == some []

/-- Shape B broken: an instruction between `bra L` and the exit label, or the exit branch going elsewhere. -/
def shapeBGap := "
.reg .b32 %r<8>;
mov.b32 %r2, 0;
mov.b32 %r3, 0;
{
.reg .pred P1;
LAB_WAIT:
mbarrier.try_wait.parity.shared::cta.b64 P1, [%r2], %r3;
@P1 bra DONE;
bra LAB_WAIT;
add.s32 %r5, %r5, 1;
DONE:
}
ret;"

#guard (loops shapeBGap).toOption == some []

def shapeBElsewhere := "
.reg .b32 %r<8>;
mov.b32 %r2, 0;
mov.b32 %r3, 0;
{
.reg .pred P1;
LAB_WAIT:
mbarrier.try_wait.parity.shared::cta.b64 P1, [%r2], %r3;
@P1 bra OUT;
bra LAB_WAIT;
DONE:
}
add.s32 %r5, %r3, 1;
OUT:
ret;"

#guard (loops shapeBElsewhere).toOption == some []

/-- Two labels at one pc are one place: an exit to `OUT`, which labels the pc `DONE` does, is shape B's exit, as a back
branch to either of two labels at the head is the branch back. Which label the text names is no distinction. -/
def shapeBSamePc := "
.reg .b32 %r<8>;
mov.b32 %r2, 0;
mov.b32 %r3, 0;
{
.reg .pred P1;
LAB_WAIT:
mbarrier.try_wait.parity.shared::cta.b64 P1, [%r2], %r3;
@P1 bra OUT;
bra LAB_WAIT;
DONE:
}
OUT:
ret;"

#guard (loops shapeBSamePc).toOption == some [("wait", 2, false)]

def twoHeads := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<4>;
mov.u64 %rd1, 0;
L1:
L2:
ld.acquire.gpu.global.b32 %r1, [%rd1];
setp.eq.s32 %p1, %r1, 0;
@%p1 bra L1;
ret;"

#guard (loops twoHeads).toOption == some [("spin", 1, true)]
#guard (loops (twoHeads.replace "bra L1" "bra L2")).toOption == some [("spin", 1, true)]

/-- A special register that changes while the thread runs (`%globaltimer`, S:47588–47600): a line reading one, as a
timed-out spin does, is not a line, so no loop; one fixed for the run (`%tid.x`) is. -/
def timedSpin := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<12>;
mov.u64 %rd1, 0;
mov.u64 %rd9, 0;
L:
mov.u64 %rd2, %globaltimer;
ld.relaxed.gpu.global.b32 %r1, [%rd1];
setp.eq.s32 %p1, %r1, 0;
setp.lt.u64 %p2, %rd2, %rd9;
and.pred %p3, %p1, %p2;
@%p3 bra L;
ret;"

#guard (loops timedSpin).toOption == some []
#guard msg (timedSpin.replace "mov.u64 %rd2, %globaltimer;" "mov.u64 %rd2, %rd9;") == oneSetp
#guard msg (timedSpin.replace "mov.u64 %rd2, %globaltimer;" "cvt.u64.u32 %rd2, %tid.x;") == oneSetp
#guard (loops (timedSpin.replace "mov.u64 %rd2, %globaltimer;" "mov.u64 %rd2, %clock64;")).toOption == some []

/-- The timer rule with a one-`setp` exit: the timer's read before the poll is no line, so no loop; a special register
fixed for the run is a line, hoisted. -/
def timedOne := "
.reg .pred %p<4>;
.reg .b32 %r<4>;
.reg .b64 %rd<12>;
mov.u64 %rd1, 0;
L:
mov.u64 %rd2, %globaltimer;
ld.relaxed.gpu.global.b32 %r1, [%rd1];
setp.eq.s32 %p1, %r1, 0;
@%p1 bra L;
st.global.u64 [%rd1], %rd2;
ret;"

#guard (loops timedOne).toOption == some []
#guard (loops (timedOne.replace "mov.u64 %rd2, %globaltimer;" "cvt.u64.u32 %rd2, %tid.x;")).toOption == some [("spin", 2, true)]
#guard (loops (timedOne.replace "mov.u64 %rd2, %globaltimer;" "mov.u64 %rd2, %clock64;")).toOption == some []

end Lachesis.Tests.FrontLoop
