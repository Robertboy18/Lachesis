# T1487 (B300): a generic read of a multicast `try_cancel` response, right after the reader's own wait observed its completion, never differed from a proxy-fenced re-read, in two- and four-CTA clusters, at the issuing rank and the receiving ranks, by the issuer's thread and by another warp: HW0 cal., beyond delay

**Question.** D-CLCF (`Lachesis/SURFACE.md`, "a `try_cancel` response's observed completion is followed by a bulk copy's implicit generic-async proxy fence"; an order from hardware) lets a thread read a response's bytes with an ordinary load once its wait has observed the response's `complete_tx`. PTX gives `try_cancel` no proxy fence of its own. Its example reads the response with `ld.shared.b128` right after a `.cluster` acquiring wait, with no fence ([S:30441–30449](../../../reference/ptx-isa-9.4.txt#L30441)). inventory ranked this first among the looser departures. Four central kernels read a multicast response in multi-CTA clusters this way: an elected `try_cancel.multicast`, a `try_wait.parity` loop with a suspend hint, then `ld.shared.v2.b64` or `.b128` of the slot (fa4-clc-causal:785–798; c70-blackwell-gemm:1204–1240; cutlass-sm100-streamk:1422–1439; cutlass-sm100-fp8-amax:913–930).

Earlier records:
- T1176: a non-multicast read, calibrated beyond delay.
- T1172 and T1157: writes, calibrated beyond delay.
- T1127: one-CTA clusters only, delay not excluded.
- T1224: a four-CTA multicast read after one `.acquire.cta` answer, 0 differing of 1,119,729. Its calibration was a store before the wait, not the read's own timing.
- T1141: four-CTA writes, delay not excluded.

This record times the read against a calibration of the read itself, in the question's own lag bins. Is it ever different from the response, at any rank of a two- or four-CTA cluster?

**Program** (`hardware/tests/clc-mcast-read/test.cu`, `run.sh`, `audit.py`). The grid is 16 × 148 CTAs of 64 threads, in clusters of K = 2 or 4, so `try_cancel` usually finds a pending cluster to cancel (cancelled clusters never run).
- Every CTA's thread 0 writes a 16-byte marker (`0x5a5a5a5a` in each word) over its slot. It initializes a count-one barrier, runs `fence.mbarrier_init.release.cluster` and `fence.proxy.async.shared::cta`, and arms the barrier with `mbarrier.arrive.expect_tx.shared::cta.b64 _, [bar], 16` (fa4-clc-causal:780–785).
- A cluster barrier follows. Each thread then reads `%clock64` (the trial's start).
- Rank 0's thread 0 issues `clusterlaunchcontrol.try_cancel.async.shared::cta.mbarrier::complete_tx::bytes.multicast::cluster::all.b128 [slot], [bar]`. The response lands in every rank's slot and completes every rank's barrier.
- In every rank the reader acts by mode. The reader is the issuer's thread, thread 0 (R 0), or warp 1's lane 0 (R 1); with R 1 thread 0 also waits.
  - `cal`: spins until `delay` cycles after its start, reads the slot with `ld.shared.v2.b64` without waiting, then waits. Delay is 0–4,096 cycles: 14 values.
  - `q`: the kernels' wait, `mbarrier.try_wait.parity.shared::cta.b64 P, [bar], 0, 10000000` in a loop (the default `.acquire.cta`), then at once `ld.shared.v2.b64` of the slot.
  - `ref`: the wait, `fence.proxy.async.shared::cta`, then the read. This is PTX's order, the control.
- The reader then runs `fence.proxy.async.shared::cta` and re-reads the slot (`ld.volatile`). A trial is *differing* when the first read differs from this reference. It is *nomark* when the reference still holds the marker, meaning no response landed.
- Each trial's start-to-read lag, to just after the first read issues, goes in a 64-cycle bin. Trials are counted apart for rank 0 (the issuing rank) and the other ranks.
- `__syncthreads`, a cluster barrier and `mbarrier.inval` end the CTA.

The same-bin rule (T1157, T1172): each bin's calibration rate (all delays pooled) times the question's trials in that bin, summed, predicts how many question reads would differ if observing completion did not order the read (`samebin.py`, whose output is `outputs/same-bin.txt`).

**Runs.** 4,096 launches per row and delay under ptxas 13.3 (V13.3.73), 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115) and 13.2 (V13.2.78) for `sm_103a`, and the driver JIT (compute_103a PTX from nvcc 13.3, driver 620.70.10, release 13.5). It ran on GPU 7 through `bus run` backfill, entry `…-131151-…` (shared with T1486's run 2), 13:24–13:25 EST. Every build exited 0. A smoke run of the 13.3 build (8 launches, `outputs/smoke-13.3.txt`) preceded it and is not counted.

**Result.** No question read and no reference read ever differed, and no trial was *nomark*, in any build:

| row | rank | `q` differing / trials, six builds | predicted per build | `ref` differing / trials | `ref` predicted per build |
|---|---|---|---|---|---|
| K 2, R 0 | issuing | 0 / 14,608,344 | 449,857–466,984 | 0 / 14,607,010 | 449,372–467,893 |
| K 2, R 0 | others | 0 / 14,608,344 | 455,071–471,680 | 0 / 14,607,010 | 454,715–471,665 |
| K 2, R 1 | issuing | 0 / 14,556,662 | 450,829–476,896 | 0 / 14,556,663 | 448,145–470,294 |
| K 2, R 1 | others | 0 / 14,556,662 | 450,116–478,124 | 0 / 14,556,663 | 446,833–470,934 |
| K 4, R 0 | issuing | 0 / 7,566,349 | 314,252–371,550 | 0 / 7,566,795 | 313,030–370,397 |
| K 4, R 0 | others | 0 / 22,699,047 | 943,920–986,203 | 0 / 22,700,385 | 941,089–980,427 |
| K 4, R 1 | issuing | 0 / 7,563,131 | 262,543–284,586 | 0 / 7,562,674 | 260,602–284,395 |
| K 4, R 1 | others | 0 / 22,689,393 | 782,279–845,492 | 0 / 22,688,022 | 775,357–844,798 |

The calibration differed in most trials at short delays, under 13.3 with K 2, R 1, other ranks:
- delay 0: 2,085,236 of 2,431,062;
- delay 256: 1,691,782 of 2,431,370;
- delay 512: 458,300 of 2,436,726;
- delay 640: 89,753 of 2,427,190;
- delay 768: 631 of 2,426,397;
- delay 1,024: 15 of 2,425,024.

So the response lands, at the issuing and the receiving ranks alike, about 300–800 cycles after the request. The question's reads fall in the same span, nearly all at 320–1,023 cycles (a few stragglers up to the last bin, `outputs/same-bin.txt`).

Under 13.3 (K 2, R 1), 7.7% of the question's reads fell in the 320–383 bin, where the calibration differed in 77% of its trials. 9.9% fell at 384–447 (36%), 10.2% at 448–511 (44%) and 18.2% at 576–639 (20%). Restricting the prediction to bins with at least 1,000 calibration trials changes it by under 1%. The calibration's rate alternates between neighbouring bins (T1176's overshoot effect: a delay's trials land mostly in one bin and overshoot into the next), which the pooled per-bin rates carry. The prediction stays in the hundreds of thousands per row whichever way the bins are read.

**SASS** (`outputs/audit.txt`, `audit.py`; `sass-excerpts.txt`, from each wait loop to the next `LDS.128`, for every `q` and `ref` kernel in every build). The request is `UGETNEXTWORKID.BROADCAST` in every build, issued in an `ELECT` loop.
- **The question's path** (`q`): the wait loop (`SYNCS.PHASECHK.TRANS64.TRYWAIT`, `NANOSLEEP.SYNCS 0x989680`, `SYNCS.PHASECHK.TRANS64`, `@!P0 BRA`), then the loop's exit branch and three to six address instructions, then the `LDS.128`. There is no `MEMBAR`, `FENCE`, `ERRBAR` or `CCTL` between, in every build. The machine decides the question.
- **The control's path** (`ref`): `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` between the wait and the read.
- **The calibration**: its `LDS.128` follows the clock spin with no wait before it.

**What a zero shows and what it cannot.** On one B300, in six builds, a generic read issued just after a thread's own wait observed a multicast response's completion was never different from the response. That held at the issuing rank and at every receiving rank of two- and four-CTA clusters, for the issuer's own thread and for another warp, while unwaited reads at the same times differed in hundreds of thousands of trials per row. Any lag between the barrier's completion and the response's visibility to a generic read is shorter than the question's path: the wait loop's exit branch and three to six instructions. So the machine keeps the order D-CLCF grants for the reads the four kernels make, in fa4-clc-causal's spelling. It does not test:
- a thread the observer releases to (D-CLCF's reach through `Cross`; T1119 found no window);
- `.b128` loads (here `.v2.b64`) or the `.cluster` acquire of PTX's example;
- a wait without the suspend hint.

**Caveats.** B300 only, one GPU. GPU 7 also carried another process, using 41.3 GB and showing 100% utilization when the run began (`outputs/gpu-132352.txt`), though the board listed it free. That spreads the calibration's lags (its mean lag at delay 768 was 4,735 cycles), which the per-bin rule absorbs.

**Files.**
- `outputs/run-<build>.txt`: every row's counts and lag bins.
- `outputs/same-bin.txt` (`samebin.py outputs`): per build, row and rank group, the question's and reference's differing reads and trials, the predictions and the question's bin range.
- `outputs/audit.txt`, `outputs/jitsass.txt`, `outputs/gpu-132352.txt`, `outputs/bus.txt`, `outputs/build.txt`, `outputs/smoke-13.3.txt`.
- `sass-excerpts.txt` and `sha256.txt`.

Raw outputs (binaries, full SASS, the JIT's PTX and cubin) are in `<hw-outputs>/t1487/` on our B300 node (`SHA256SUMS`). To rerun: `hardware/tests/clc-mcast-read/run.sh build OUT`, then `run.sh run OUT GPU 4096`. B300 only: `try_cancel` needs sm_100 or later, so nothing is owed on the H200.
