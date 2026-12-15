# The tools

Nothing here is trusted. The checker searches a litmus test's runs for what the model allows, and every run a verdict rests on is handed to a check proved against the model's own definitions. Run both executables from `Lachesis/`.

## `evtchk`: litmus tests against the model

`lake exe evtchk FILE...` reads each `.litmus` file with the front end and decides it in two steps.

1. **The search** ([Search.lean](Search.lean), [Check.lean](Check.lean)) runs the thread step over the test's threads, trying only the values the test itself writes, and judges each execution it builds with the checker, which restates the model's relations over numbers. It looks for the test's outcome, for faults, for a thread left with no valid step and for hangs.
2. **The check** ([Cert.lean](Cert.lean)) takes each run the verdict rests on, re-runs its steps through the thread relation `Valid`, and decides the model's own definitions on the execution they make. A yes is a theorem about the model, given that Lean compiles the check correctly, as with `native_decide`: `Cert.admits` (complete runs with an admitted execution showing the outcome) or `Cert.not_safe` (`¬Prog.Safe`, by something wrong, a fault at the end, a thread with no valid step, or a hang).

Each file gets one line: its mark, the file, its expectation, the verdict, the search's size and time, and the check's word.

- **Verdict** ([Runner.lean](Runner.lean), `markOf`): the program is `bad [faults]` (`race`, `undefined`, `hang` and the others), `clean`, or, where the search was not exhaustive, `no fault found`; the outcome is `outcome admitted`, `outcome forbidden` or `outcome not found`. `UNDECIDED` in front means the search left the expectation open; `search stopped at the witness` means it stopped once it had found what the mark needs; a reason in parentheses says why the search was not exhaustive. `clean` and `outcome forbidden` mean that the search found no such run.
- **Mark** (`judge`): `PASS` or `FAIL` against the expectation; `MISS` where the model admits an outcome marked `forbidden`, or finds bad a program marked `clean`, which costs completeness, not soundness; `REFUSED` where the front end refuses the program by name (`REFUSED-MISS` if the test expects a forbidden outcome or a clean program); `NOTCOV` where it does not cover it, or where the `expect` line names a departure `SURFACE.md` does not list. An undecided verdict is a failure.
- **Check** ([Main.lean](Main.lean)): `checked`, every part of the verdict stands on a run the check accepted; `unchecked`, some part stands on a run the check could not decide, with the reason (past its time limit, a stuck step it does not decide, a Tensor Memory grant or free whose cells the search leaves out, or no run handed over); `refused`, the check rejected every run for some part, which then leaves the verdict before the mark is given; `-`, nothing needed checking.

`--audit` ([Audit.lean](Audit.lean)) covers the other direction: on the checker's candidate executions it decides the model's definitions and reports wherever the model says yes and the checker no, the side a `forbidden` or `clean` verdict rests on. `--time S` stops the search after `S` seconds, and `--full` runs the full search instead of stopping once the mark is decided. Given a `.ptx` file, `evtchk` only decodes it, printing `DECODED`, `REFUSED` or `NOTCOV`.

## `frontcorpus`: the front end over its kernels

`lake exe frontcorpus` ([Corpus.lean](Corpus.lean)) decodes every kernel the kernels folder's `index.json` marks `central`, printing `DECODED` (with the decode's warnings) or the reason it does not decode; a kernel `refusedCentral` lists passes by being refused by name instead. It then regenerates one probe statement for every spelling the table reads and compares each with [ReadProbes.tsv](ReadProbes.tsv), so a slip in one form shows. It exits 1 if either check fails.

## The litmus file format

The format is documented in [Runner.lean](Runner.lean)'s module comment, and the tests themselves in [litmus/README.md](../../litmus/README.md).

## Other modules

[Extend.lean](Extend.lean) and [ExtendRel.lean](ExtendRel.lean) carry the check's judgments from an execution over the locations a run touches to every location; [Exact.lean](Exact.lean) shows why the search's reductions change no verdict, some steps proved and the rest argued in its comment; [ApproxCheck.lean](ApproxCheck.lean) gives the check its witnesses for approximate results, and [ApproxMono.lean](ApproxMono.lean) proves that rounding to nearest into `.f32` is monotone, a lemma the decided programs on approximations use.
