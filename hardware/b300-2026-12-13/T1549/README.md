# T1549 (B300) — an acquiring wait on completed phase 0 that reads phase 1's unfinished release and relaxed arrives: warp 0's load of x never read 0 in one CTA, but the same chain without the mbarrier never did either

**Question.** `litmus/mbarrier/mbarrier-phase0-parity-wait-reads-incomplete-phase1-hides-race.litmus` (one CTA of 96 threads, lane 0 of warps 0, 1, 2). Phase 0 of a count-3 barrier is complete before `bar.sync 0`. Warp 2 stores `x`, arrives `.release.cta` on phase 1, waits for phase 0 (true at once) and stores the relaxed flag `f1`. Warp 1 waits for `f1`, arrives `.relaxed.cta` on phase 1 (which never completes) and releases `f2`. Warp 0 acquires `f2`, waits for phase 0 with `.acquire.cta` and loads `x`. PTX's text reads two ways (the litmus file's notes): warp 1's arrive may come before warp 2's in the barrier word's order, and then the load races the store; or No Thin Air (S:7474–7477) forbids that order through warp 2's wait, the model's reading (D-TIME). Does the load ever read `x = 0`? The litmus file was `expect bad` with no GPU run.

**Result.** **Never: 0 of 90,931,200 trials under each of ptxas 13.3, 12.9 and the driver JIT**, while the calibration CA, the same program with warp 1 not waiting for `f1`, read 0 in 76,741,163, 71,778,799 and 77,349,078 of 90,931,200 in the same processes. **Not separating:** CB, the chain with warp 2's arrive and wait removed (`st x; st.relaxed f1`), never read 0 either, nor did CBP with `x`'s line first loaded into the CTA's L1. Within one CTA, one thread's two global stores were never seen out of order by another warp, as T553 and T1542 found. So the zero shows that this machine does not produce the outcome at this placement. It does not tell PTX's two readings apart: the race's reordering never had a window. Status HW0 cal. (CA, a timing window), not separating (CB).

| row | program | ptxas 13.3 | ptxas 12.9 | driver JIT |
| --- | --- | --- | --- | --- |
| Q | the litmus program | **0** / 90,931,200 | **0** / 90,931,200 | **0** / 90,931,200 |
| CA | calibration: warp 1 does not wait for `f1` | 76,741,163 | 71,778,799 | 77,349,078 |
| CB | warp 2: `st x; st.relaxed f1` (no arrive, no wait) | 0 | 0 | 0 |
| CC | warp 2: `st x; arrive.release; st.relaxed f1` (no wait; the model calls it racy) | 0 | 0 | 0 |
| QP | Q, warp 0 first loading `x` (reads 0) before `bar.sync 0` | 0 | 0 | 0 |
| CBP | CB with the same priming load | 0 | 0 | 0 |

Each cell is the count of trials in which warp 0's load of `x` read 0, of 90,931,200 (1,184 CTAs × 256 trials × 300 launches). No value other than 0 or 1 was read. CA's stale share grows with warp 2's delay before its store: from 0 (0 or 5 of about 5.68M) at no delay to 48–51% at 256 cycles (25% under 12.9) and over 99.5% from 3,072 cycles, in every build ([outputs/run.txt](outputs/run.txt)). An earlier run of rows Q, CA, CB and CC alone gave the same zeros, CA 76,692,183, 71,689,619 and 77,367,565 ([outputs/run-first-four-rows.txt](outputs/run-first-four-rows.txt)). Rows 0–3 of `test.cu` were the same then; rows 4–5 were added after it.

**Harness** ([test.cu](test.cu), [run.sh](run.sh)). Lane 0 of each warp runs the litmus thread's instructions verbatim in inline PTX, with `.global` addresses formed by `cvta.to.global`; lanes 1–31 only meet `bar.sync 0`. Each CTA runs 256 trials. Each trial has its own barrier word, initialized by thread 0 before the trial's `bar.sync 0`, and its own `x`, `f1` and `f2`, each a separate 128-byte line in one of three allocations, all zeroed before every launch. Before its `st x`, warp 2 spins d cycles on `%clock64`, d = 256 × (hash of launch, CTA, trial mod 16), the same draw in every row. Rows are compile-time template instances, every kernel loaded before the first launch, launched in turn within each round. Builds: `nvcc -O3 -arch=sm_103a` with CUDA 13.3.73 and 12.9.86; `-gencode arch=compute_103a,code=compute_103a` (PTX 9.3, JIT by the driver at load).

**SASS** ([sass-excerpts.txt](sass-excerpts.txt): row Q whole in every build, and every row's memory, barrier and clock instructions). Every build keeps row Q in written order:
- warp 0: an `LDG.E.STRONG.SM` loop on `f2`, then a `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop, then `LDG.E` of `x` after the loop's exit;
- warp 1: an `LDG.E.STRONG.SM` loop on `f1`, then `SYNCS.ARRIVE.TRANS64.A1T0`, `MEMBAR.ALL.CTA` and `STG.E.STRONG.SM` of `f2`;
- warp 2: the `CS2R SR_CLOCKLO` spin, then `STG.E` of `x`, `SYNCS.ARRIVE.TRANS64.A1T0`, a `TRYWAIT` loop and `STG.E.STRONG.SM` of `f1`.

Warp 2's `.release.cta` arrive has no `MEMBAR` before it: it is the same `SYNCS.ARRIVE.TRANS64.A1T0` as warp 1's relaxed arrive, as in T1543. ptxas 12.9 also keeps thread 0's unused `test_wait` (`SYNCS.PHASECHK.TRANS64`), which 13.3 deletes, and passes the parity operand as `RZ`. The JIT cubin was written by `cuLink` from the same PTX and has the same order. The control rows differ from Q only where the source does. The priming `LDG.E` of QP and CBP issues before `BAR.SYNC`. Full dumps, the JIT PTX and cubin are kept on the node (`<hw-outputs>/b300-2026-12-13/T1549/`), hashed in [sha256.txt](sha256.txt).

**Reading.**
- Warp 0's acquiring wait never let its load miss warp 2's store in this shape on the B300, under three toolchains.
- The calibration shows that the detector sees a stale `x` at this placement when nothing orders the load after the store.
- The zero does not separate the two PTX readings: CB removes every order between `st x` and the load except one thread's program order of two stores to different lines, which PTX leaves racy, and CB never read 0 either. So no reordering window opened in one SM, with or without `x` primed in L1.
- The order the racy reading needs (warp 1's arrive before warp 2's in the barrier word) was never observable here, since `x`'s store already precedes `f1`'s in what the SM delivers.
- Label for the litmus file: `unseen` (never observed; PTX open both ways), the outcome written `reads 0 1 0`, since [T1551](../../b300-2026-12-14/T1551/README.md) read the step this record could not: the barrier word took warp 2's arrive first in all 90,931,200 trials per build of the program with warp 1's arrive counted, and of the same without warp 2's wait, while its calibration read warp 1's first in 84.4M of 90.9M. This record alone, not separating, had left the test `bad`.

**Run.** 2026-12-13, 22:03–22:07 EST, our B300 node, GPU 0 (B300 SXM6 AC, UUID GPU-847c0728…, chosen as free on the board with no booking), held as backfill through the agent board (`bus run --gpus 0 --kind other`), pinned by UUID in each run, inside a 128 GB `systemd-run` scope. Driver 620.70.10 (CUDA 13.5 driver API). Another tenant's process, not on the board, shared the GPU (18–26 GB in use, 24% utilization at the run's start and end). Each build's process took under 10 s.

**Caveats.**
- B300 only; one placement, the litmus file's own (one CTA, lane 0 of three warps).
- The zero is calibrated only by a timing window (CA), not by a reordering window: CB and CBP never fired, so the result cannot say that the mbarrier, rather than the SM's in-order delivery of one thread's stores, kept `x` fresh. A cross-SM placement, where store reordering is known to show (T553's peer CTA), cannot hold this test: its barrier is `.shared::cta`, so all three threads share one CTA.
- The other lanes of each warp meet `bar.sync 0`, where the litmus file launches only the three listed lanes.
- The JIT build's SASS comes from a `cuLink` of the same PTX, not from the module the run loaded.

**Files.** [test.cu](test.cu) (harness), [run.sh](run.sh) (builds, SASS dumps, runs), [outputs/run.txt](outputs/run.txt) (the six-row run), [outputs/run-first-four-rows.txt](outputs/run-first-four-rows.txt), [sass-excerpts.txt](sass-excerpts.txt), [sha256.txt](sha256.txt).
