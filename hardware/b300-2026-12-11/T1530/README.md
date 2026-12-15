# T1530 (B300): the second blind test — copies, proxy fences and Tensor Memory, the model's verdicts frozen first

**Question.** T1510's 1,100 random programs never showed an outcome the model forbids, but only its fence, release and acquire edges calibrated (a weakened twin showed its outcome, so the harness could have shown a failure). Is the model as good on asynchronous copies, proxy fences and Tensor Memory, the parts of PTX the Blackwell and copy kernels lean on? Here 319 programs and their twins were generated at random around those ordering edges (seed 20261212), the checker's verdict on each was committed and pushed, and only then did a B300 run them.

**The edges and their evidence** (`table.md`: its survey written before the weights were set; the pilots' results and gen2's mapping added after the draw, before any run): for each ordering edge the 10 Blackwell and 6 copy kernels use, whether weakening it has shown on a B300 and how; gen2's edge kinds mapped to its rows; the pilots.

**Programs** (`hardware/tests/triblind/gen2.py`, its docstring and `DIST`; `distribution.json` holds the seed, the weights, the stopping rule's count and the programs per edge kind). Each program hands a datum D from a producer P to a consumer C (`mp`: P writes D, signals, C waits and reads D; the outcome is the stale value) or back (`war`: C reads D, signals, P overwrites D; the outcome is the overwrite), directly or through a relay R (25%). D is global, shared (a cluster peer reaching it remotely) or Tensor Memory. P's and C's accesses are generic loads and stores, bulk copies in either direction (`cp.async.bulk`, completed on an mbarrier or a bulk group), `cp.async` (a group or `cp.async.mbarrier.arrive.noinc`), or `tcgen05.st`/`ld`; the copy's source or destination is the communicated datum, one copy may feed another, and a relay may follow a completion. Signals: a global or shared flag (release, fence then relaxed store, or `red.release`), an mbarrier arrive, `bar.sync` (same CTA), `barrier.cluster` (cluster) or the copy's own completion. Placements: same CTA (warps), two or three CTAs of a grid, a cluster. Random sizes, strides (the checked word's width and offset), widths, mbarrier phases completed in setup first, parity, scopes wider than needed (20%), and proxy-fence spellings. The ordering between an access and its signal is built from components, each one ordering edge; each program has one **twin** per edge (that edge weakened: a wait moved after the signal, a fence dropped or its scope lowered, a release or acquire made relaxed, `cp.async.mbarrier.arrive.noinc` made a plain arrive) and one more, `L`, which moves the signaller's access after its signal: a calibration of the shape, not of an edge. The stopping rule: 300 programs, then on until every edge kind drawn has a twin in 20 programs (`--floor 20`): 319 programs. No program was written by hand or dropped for its verdict.

**The model's program and the run's.** The checker cannot decide copies of kilobytes (16 B: 0.15 s; 256 B: 6.5 s; 1 KiB: 102 s; 4 KiB: undecided at 120 s), so each program has two texts from one spec (`render(spec, weak, mode)`): the model's copies Sm bytes (16, 32 or 64), the run's Sr bytes (4, 8 or 16 KiB), every copy size, `expect_tx` count, tile and source array scaled, the checked word moved to the copy's end in both (`o+Sm−4` and `o+Sr−4`). The run's tiles are zeroed only in their last 16 bytes where the model zeroes all of them. The run may queue harness-private bulk copies ahead of the program's own (`pad`, 32 or 128 KiB, through `hpad`/`hpadg`), never in the model. `cp.async` and tcgen05 accesses are not scaled. A Tensor Memory role is one lane in the model standing for its warp; the run runs the whole warp, lane 0 doing single-thread steps.

**Verdicts** (`verdicts.tsv`: the checker `evtchk-land` of `reset` fd3edf872's land build, never rebuilt, `--full --time 120`, under `ulimit -v 64000000`, 24 at once; columns: name, exit (the pipeline's status, 0 for every file, not the checker's), mark, file, expectation `unseen`, verdict, execs, programs, time). `guard.tsv`: every file whose verdict says the outcome is forbidden, rechecked with its `final` set to the value the ordered run gives (v for mp, 0 for war), which must be admitted, so an unreachable final never counts as forbidden. `verdict-tallies.txt`: `analyze2.py` on the verdicts alone, before any run.

**Counting rules, fixed before any run** (`hardware/tests/triblind/analyze2.py`'s docstring):
- A verdict's program part is `clean`, `race` (its only fault a race), `race?` (a race witness, the rest of the search stopped at the time limit), `bad`, `undecided` (time limit, or the hang search undecided: `stall search undecided`), `refused` or `notcov`; its outcome part `forbidden`, `admitted` or `open`. A file runs only if `clean`, `race`, or `race?` with its outcome admitted: none the model says may hang, is undefined or refused, none whose hang search did not finish.
- A twin calibrates its edge when its outcome is admitted, it ran without hang or fault, and its outcome was seen in at least K = 3 instances. A forbidden original's ordering edges are the twins the model does not forbid (outcome admitted or open); a twin the model still forbids marks an edge the model calls redundant and is itself a forbidden test. **Calibrated**: at least one ordering edge's twin calibrates; **strictly calibrated**: every one does. Per edge kind and group: forbidden clean originals with that ordering edge, those whose twin on it calibrated, of those how many showed their own outcome, and the one-sided 95% upper bound (Clopper–Pearson).
- One pass per toolchain is counted, with launches per file fixed before the run; reruns are reported apart. Every run file with a forbidden outcome seen is listed as wrongly ruled out, calibrated or not; before calling one real: rerun it alone with four times the launches, read its SASS, reduce it, open PTX's lines.
- A final's word starts at a sentinel no write gives (`0xA5A5A5A5`): a lost consumer store reads as a value from no write (counted apart), never as the stale 0.

**Harness** (`export2.py`, `blindrun.cpp` and `run.py`, `run2.py`). As T1510's v2 harness (`spin_after_setup`), with these differences: every global is an array of per-instance slots of its own size; roles in grid and cluster placements are dispatched by their litmus CTA number (the cluster rank `mapa` names); Tensor Memory warps run whole (warps 0 and 4, one lane quadrant), `bar.warp.sync` before each `.sync.aligned` step; the harness's pad queue; finals checked per instance (`cnt` 0: instances showing every final, 1: a final value no write gives, 2: instances, 3: rendezvous given up).

**Pilots** (trial seeds 2 and 3, never the blind seed; not part of the result). Pilot 1 (try2) faulted at once: a pad copy of 16 KiB from an 8 KiB array, fixed before pilot 2. Pilot 3 (try3, 100 files) showed one cluster program's forbidden outcome in every instance, twins and `L` alike: the exporter dispatched cluster roles by thread order, so P's `mapa …, 0` store went to its own CTA's tile; fixed by dispatching on the litmus's CTA number (pilot 4: 0 of 153,600). Pilot 4 (try3, 186 files, 400 launches): no fault, hang or value from no write; async-completion twins of forbidden originals calibrate (11 of 14 run), proxy-fence twins rarely (1 of 13 run), thread-edge twins rarely (2 of 29 run). A fresh critic's report (reproduced in the job's final report) led to the per-edge counts, the sentinel, the ordering-edge definition, running `race?` twins, the placement weights and the floor rule, all before the blind seed was drawn.

**Tensor Memory.** Every Tensor Memory hand-off with an initial value tried left the checker's hang search undecided (`no fault found, outcome forbidden (stall search undecided)`), in 6.5 to 52 s: the try3 program c0024 and all its twins, and probes with a barrier teardown, without the relay, without the setup barrier, and with the allocator as the hand-off's receiver. A single store read once after its flag (no initial value) is decided clean in 46 s. So the 48 Tensor Memory programs (weight 0.09 for each of the two hand-offs, so each Tensor Memory edge kind keeps 20 programs) are counted but cannot enter the rate (no original is decided clean); twins with a race witness and their outcome admitted (`race?`) ran; `tcgen05.cp` and MMA are left out (the checker ran out of 64 GB on the smallest `tcgen05.cp` program).

**Run protocol, fixed with the verdicts.** One B300, as backfill beside other members' jobs, in runs of at most 15 minutes under a host time limit. ptxas 13.3 (`-arch=sm_103a -O3`) first: every runnable file, 4,000 launches each, one pass (`results-13.3.tsv`). Then ptxas 12.9 and the driver's JIT on the forbidden originals (guard passed), their twins and their `L` files, 4,000 launches each, one pass each (`results-12.9.tsv`, `results-jit.tsv`). A file seen wrongly ruled out is rerun alone afterwards, reported apart (`rerun-*.tsv`).

**Verdicts, before any run** (`verdict-tallies.txt`). Originals: 183 clean with the outcome forbidden (guard passed: 306 of 306 forbidden files), 27 race with it admitted, 11 `race?` admitted, 7 race and 5 `race?` open, 4 bad (leftover), 82 undecided (79 open, 2 admitted, 1 forbidden), none refused or not covered. Every file: 736 of 1,946 hit the 120 s limit, 3 left the hang search undecided. Tensor Memory: 344 of its 348 files hit the limit and none of its 48 originals was decided clean, so no Tensor Memory program enters the rate; its `race?` twins ran. Runnable: 1,504 files (305 clean, 885 race, 314 `race?`).

**Model size against run size** (`model-size-check.tsv`). The 207 originals whose model text depends on Sm were decided again at the other size (16 B for those drawn at 32 or 64, 64 B for those at 16): of the 115 pairs both sizes decide, all 115 agree (program and outcome); the other 92 are undecided at one size or both (the time limit), none contradicting.

**Runs** (one B300 SXM6 AC, `sm_103`, driver 13050, gpu backfill beside another member's job; `results-*.tsv` hold blindrun's lines: `name OK launches c0..c7 seconds`, c0 the instances showing the outcome, c1 those with a final value no write gives, c2 the instances, c3 rendezvous given up).
- `results-13.3.tsv`: every runnable file (1,504), ptxas 13.3 `-O3`, 4,000 launches each (592,000 to 2,048,000 instances per file, 1.98 × 10^9 in all), 23.6 GPU-minutes of launches, two runs (840 s and 649 s). No hang, fault, or value from no write.
- `results-12.9.tsv`: ptxas 12.9 `-O3`, the 1,004 runnable files of the forbidden originals, their twins and `L` (4,000 launches each, 1.38 × 10^9 instances, 15.5 GPU-minutes, two runs). No hang, fault, or value from no write; no forbidden outcome seen; 110 calibrated (22 strictly), none showing its outcome (`analysis-12.9.txt`).
- `results-jit.tsv`: the driver's JIT from the PTX, the same 1,004 files (4,000 launches each, 1.38 × 10^9 instances, 16.0 GPU-minutes, two runs). No hang, fault, or value from no write; no forbidden outcome seen; 109 calibrated (21 strictly), none showing its outcome (`analysis-jit.txt`).

**Results** (`analysis-13.3.txt`, `analyze2.py`).
- Wrongly ruled out: none. No file whose outcome the model forbids showed it: 183 originals and 122 twins the model forbids (102 of them proxy-fence drops, `proxy:P` 52 and `proxy:C` 50: 100 twins of forbidden originals, which the model calls redundant, and 2 of undecided originals), 4,000 launches each.
- Called clean or race but hung, faulted or gave a value from no write: none.
- Calibrated (at least one ordering edge's twin showed its outcome ≥ 3 times): 110 of the 183 clean forbidden originals (102 through a copy's completion, 5 through a proxy fence at a copy's source, 3 only through a thread release, acquire or fence); the forbidden outcome seen in 0; one-sided 95% upper bound 2.69%. Strictly calibrated (every ordering edge): 21, seen in 0, bound 13.3%. Of the other 73, 2 have no ordering edge the model does not forbid (every twin forbidden).
- Per edge kind (clean forbidden originals with that ordering edge; calibrated on it; strictly calibrated; seen; 95% bound on the calibrated):

| Edge kind | Programs | Calibrated on it | Strictly | Seen | 95% bound |
|---|---|---|---|---|---|
| complete:bload | 64 | 42 | 1 | 0 | 6.9% |
| complete:bstore | 25 | 17 | 0 | 0 | 16.2% |
| complete:bstore.read | 3 | 1 | 0 | 0 | 95% |
| complete:cpa | 58 | 46 | 20 | 0 | 6.3% |
| done:noinc | 29 | 19 | 19 | 0 | 14.6% |
| proxy:P | 23 | 0 | 0 | 0 | — |
| proxy:C | 17 | 0 | 0 | 0 | — |
| proxy:src | 39 | 2 | 0 | 0 | 77.6% |
| proxy:gsrc | 43 | 5 | 1 | 0 | 45.1% |
| rel | 85 | 16 | 0 | 0 | 17.1% |
| acq | 84 | 0 | 0 | 0 | — |
| fence | 65 | 5 | 0 | 0 | 45.1% |
| rel:cbar | 15 | 3 | 1 | 0 | 63.2% |
| complete:tst, complete:tld, tcfence:before, tcfence:after | 0 (no Tensor Memory original decided) | — | — | — | — |
| group async completion | 144 | 102 | 21 | 0 | 2.9% |
| group proxy fence | 103 | 7 | 1 | 0 | 34.8% |
| group thread release/acquire/fence | 132 | 24 | 1 | 0 | 11.7% |

- Proxy fences: of 140 `proxy:P`/`proxy:C` twins, the model calls 100 redundant (forbidden; none seen) and admits 40, none of which showed: these edges stay uncalibrated, as the table predicted for the reader's fence after an observed completion (5d) and unlike the records' flooded writer-side windows (5a), which this harness does not flood.
- Tensor Memory twins that ran (139, all `race?`: wait::st/ld moved, tcgen05 fences dropped, release, acquire and fence weakened): none showed its outcome; 5 of 48 `L` files did. As the records say (T1447, T512, T812, T832, T1508, T1522), only an access issued after its signal shows on a B300.
- The shape calibration `L` showed in 81 of the 141 forbidden originals that ran it.
- A generator defect, found after the run: for `mp shared bload bstore` without a completion signal, gen2 homes D in P's CTA (the bulk load's rule) and drops the bulk store's need for C's own tile, so in cluster placement C's `cp.async.bulk.global.shared::cta` reads its own CTA's unwritten tile. The 4 such originals (c0069, c0116, c0157, c0164) were judged `bad [leftover]`, so none ran or entered a count. Fixed in gen2 after the run (the consumer keeps its need for its own tile, so such a draw across a cluster is rejected); the blind set is reproduced by gen2 at 364065532.

**Both batches** (T1510 recounted per edge kind under these rules from its committed verdicts, guard and `results-13.3-v1.tsv`: its frozen totals are unchanged, 86 calibrated and 31 strictly; ptxas 13.3 in both). Programs: clean originals whose outcome the model forbids and that have the edge as an ordering edge; calibrated: on that edge; seen: the forbidden outcome, in a calibrated program; the bound is the one-sided 95% upper bound on the share seen among the calibrated.

| Batch | Edges | Programs | Calibrated | Strictly | Seen | 95% bound |
|---|---|---|---|---|---|---|
| T1510 | release made relaxed | 104 | 27 | 17 | 0 | 10.5% |
| T1510 | acquire made relaxed | 94 | 17 | 13 | 0 | 16.2% |
| T1510 | fence dropped | 229 | 53 | 21 | 0 | 5.5% |
| T1510 | fence scope narrowed | 104 | 13 | 4 | 0 | 20.6% |
| T1510 | `bar.sync`/cluster arrive, collective, proxy fence | 43 (sum of the four kinds) | 0 | 0 | 0 | — |
| T1510 | all programs | 408 forbidden | 86 | 31 | 0 | 3.4% |
| T1530 | async completion (bulk load, bulk store, `.read`, `cp.async`, `noinc`) | 144 | 102 | 21 | 0 | 2.9% |
| T1530 | proxy fence | 103 | 7 | 1 | 0 | 34.8% |
| T1530 | release, acquire, fence, cluster barrier | 132 | 24 | 1 | 0 | 11.7% |
| T1530 | Tensor Memory (wait::st/ld, tcgen05 fences) | 0 decided | — | — | — | — |
| T1530 | all programs | 183 | 110 | 21 | 0 | 2.7% |
| Both | thread release, acquire and fences | — | 110 | — | 0 | 2.7% |
| Both | all programs | — | 196 | 52 | 0 | 1.5% (strictly: 5.6%) |
