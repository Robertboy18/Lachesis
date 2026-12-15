# T1502 (B300): the proved mbarrier hand-off finishes and every reader loads the store in every launch; its `.relaxed` twin is the same machine code: right copy HW0, twin ptxas

**Question.** `Lachesis/Tests/MbHandoff.lean` proves its `text` for every one-dimensional block of one CTA: thread 0 initializes a count-1 mbarrier `flag`, all meet at `bar.sync 0`, thread 0 stores 1 to a shared word `slot` and arrives on `flag` with `.release.cta`, every other thread waits for phase 0 in a `try_wait.parity.acquire.cta` loop and loads `slot` (`output`: every reader loads 1; `ends`, `no_fault`, `defined`). Its twin `MbHandoffTwin.textRelaxed` (the arrive `.relaxed`) is bad by a race. What does the machine do with each?

**Program** (`hardware/tests/toy-kernels/`). `ptx/mb.ptx` is the text, unchanged. It stores nothing to global memory, so ptxas deletes the readers' load and the text alone can show only that every launch finishes. `ptx/mb-obs.ptx` and `ptx/mb-relaxed-obs.ptx` are the text and its twin with one added parameter and five lines storing each reader's `%value` to `obs + 4 * %tid.x` (`extract.py`'s `observed`, nothing else changed). Before each launch the harness's `poison` kernel fills every SM's shared memory with `0xDEADBEEF`, and the output words start as `0xDEADBEEF`; word 0 (thread 0, no reader) must stay so. `--traffic 1` rows run a global load/store flood from every SM throughout. Harness and calibration: T1501.

**Runs.** December 10, 16:16–16:37 EST, GPU 0 (driver 620.70.10), backfill beside other users' processes. ptxas 13.0–13.3 for `sm_103a` give one SASS for each program, so each ran from the 13.3 build; 12.9 refuses `.version 9.0`.

**Result.**

| Program | Launches (block sizes) | Checked words | Wrong words |
|---|---|---|---|
| `mb` (the proved text) | 1,230,000 (1, 2, 32, 33, 256, 1024; 30,000 beside the flood) | (finished, no fault, in every launch) | 0 hangs, 0 faults |
| `mb-obs` (the text, observed) | 3,280,000 (2, 3, 33, 256, 999, 1024; 80,000 beside the flood) | 542,635,000 | 0 |
| `mb-relaxed-obs` (the `.relaxed` twin, observed) | 615,000 (2, 33, 1024; 15,000 beside the flood) | 217,095,000 | 0 |

**SASS** (`sass-excerpts.txt`). `mb-obs`: the init `SYNCS.EXCH.64`, `BAR.SYNC.DEFER_BLOCKING`, thread 0's `STS [R3+0x8]` then `SYNCS.ARRIVE.TRANS64.A1T0`, the readers' `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop, `LDS`, `STG`. The arrive waits on no scoreboard of the store (the store sets none). `.release.cta` and `.relaxed.cta` arrives compile to the same `SYNCS.ARRIVE.TRANS64.A1T0`: `mb-relaxed-obs` and `mb-obs` are the same instructions under every ptxas (13.0–13.3), as are `mb-relaxed` and `mb`. The verbatim `mb` has no `LDS`.

**What it shows and what it cannot.** Every launch of the proved text finished, and every reader of the observed copy loaded 1 (HW0; the harness's positive controls, T1501's `bar-nobar-delay` and T1503's warp-delayed ring twin, fired on the same GPU the same hour in other runs). The machine orders thread 0's `STS` before its arrive is seen by the readers' `TRYWAIT` without a fence or scoreboard wait in the code, for the release and the relaxed spelling alike: the twin's race is hidden by ptxas, which emits the right copy's code, so no run of it can separate the two spellings on this machine. The two-dimensional litmus copy (`litmus/mbarrier/mb-handoff-2d-block-races-bad.litmus`, two inits and two arrives on a count-1 barrier, which can complete a phase no reader observed) was not run. On hardware all 64 threads of its block run (the litmus lists three), so the second `%tid.x = 0` thread's arrive completes phase 1 and readers polling parity 0 after it wait forever: a likely hang, and the task allows only two hanging copies (T1503's parity-flipped ring and T1501's `bar-skip`).

**Caveats.** One B300, shared and time-sliced. The observed copies add a global store after the load; the verbatim text's load does not exist in its SASS.

**Files.** `ptx/`, `outputs/<set>/<ptxas>/<row>.txt`, `outputs/summary.txt`, `sass-excerpts.txt`, `sha256.txt`.
