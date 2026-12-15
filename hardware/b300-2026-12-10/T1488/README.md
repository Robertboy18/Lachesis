# T1488 (B300; the H200 program written): an `mbarrier.init` followed at once by the same thread's `arrive.expect_tx` and bulk copy, or by another warp's after `fence.mbarrier_init` and `bar.sync`, was never overtaken; every ptxas holds the hand-off on the init for sm_103a and sm_90a alike: CO

**Question.** D-INIT (`Lachesis/SURFACE.md`; an order from hardware, provisional) orders an `mbarrier.init` before an arrive-on or a copy's `complete_tx` that follows it: in the same thread with nothing between, or in other threads after any synchronization. inventory ranked second the H200, where no record has tested it and two sm_90a central kernels rely on it:
- fa3-dq-postprocess:93–103: `mbarrier.init.shared::cta.b64 [mb], 1`, then at once `mbarrier.arrive.expect_tx.shared::cta.b64 _, [mb], N` and `cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [dst], [src], N, [mb]`;
- tma-scale:28–44: `init`, `fence.mbarrier_init.release.cluster`, `bar.sync 0`, then the copy.

PTX makes any operation but `init` on an uninitialized mbarrier undefined, and `init` on an initialized one too ([S:28746–28749](../../../reference/ptx-isa-9.4.txt#L28746)). It orders asynchronous operations after the thread's prior instructions only loosely ([S:7236–7244](../../../reference/ptx-isa-9.4.txt#L7236)). On the B300, T1462 (`cp.async` and its arrive-on right after `init`) and T1407 (a bulk copy right after `init`) found the order kept as compiled. This record writes the two kernels' shapes as one test that builds for sm_90a and sm_103a. It runs it on the B300 here and adds it to `hardware/tests/h200-owed/run.sh`.

**Program** (`hardware/tests/init-bulk/test.cu`, `run.sh`, `audit.py`). 4 × 148 CTAs of 64 threads, 128 trials per CTA per launch.
- **The sentinel.** At the start thread 0 makes a scratch word a count-3 barrier, arrives three times (phase 0 complete, phase 1 pending three), invalidates it and reads its bytes: `ffffe800001ffffa` on the B300, T1462's sentinel.
- **Each trial** owns a fresh 8-byte word w and 16-byte slot d. Warp 0's lane 0 stores the sentinel's bytes to w as plain data, clears d and runs `fence.proxy.async.shared::cta`. Warp 0's lanes then each queue Q = 0 or 64 shared stores (T1462's flood).
- **Modes:**
  - `same`: lane 0 runs `mbarrier.init [w], 1`, then at once `arrive.expect_tx [w], 16` and the bulk copy of 16 bytes into d, completing on w;
  - `other`: lane 0 runs the init and `fence.mbarrier_init.release.cluster`, warps 0 and 1 meet at `bar.sync 1, 64`, then warp 1's lane 0 runs the arrive and the copy;
  - `same_noinit`, `other_noinit`: the same without the init (the calibrations).
- **Detectors.** The issuer waits for phase 0 (`try_wait.parity`, at most 2^22 polls) and reads d. It is *stale* if d differs from the source, *timeout* if phase 0 never completes. Either is the init overtaken: the arrive or `complete_tx` applied to the sentinel, or the init landing over a counted arrival. Then it polls d until the copy has landed (*lost* if never).
- Each row runs in its own process.

**Runs.** 256 launches per row (19,398,656 trials), the `noinit` rows 4, under ptxas 13.3 (V13.3.73), 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115), 13.2 (V13.2.78) for `sm_103a` and the driver JIT (compute_103a PTX from nvcc 13.3, driver 620.70.10). It ran on GPU 7 through `bus run` backfill, entry `…-133625-…`, 13:36–13:38 EST. The same source was built for `sm_90a` under the five ptxas for its SASS (`outputs/build-sm90a.txt`); there is no H200 here.

**Result.** Every question row (`same_q0`, `same_q64`, `other_q0`, `other_q64`) gave 0 stale, 0 timeout and 0 lost in 19,398,656 trials, in every build. Every calibration process (`noinit`, four per build, 24 in all) ended in `cudaErrorLaunchFailure`. The earlier runs (`outputs/earlier/`):
- **Run a** (first version, all rows in one process, a 4,000-cycle wait after the read): 13:26, a 4-launch smoke of 13.3 (GPU 7 at 20%). The calibration went stale in 227,328 of 303,104 trials (Q = 0, both forms), 18,997 with 9 timeouts (`same`, Q = 64) and 59 (`other`, Q = 64), with no fault. At 256 launches (13:27, GPU 7 at 100% from another process) its `same_noinit_q0` faulted the launch in every build, ending each process.
- **Runs b and c**: per-row processes, polling until the copy landed. The calibrations faulted at 256 launches and at 4.
- **Run d** (13.3): a 2,000,000-cycle spin before exit added. They faulted at 16.

So the fault is not a CTA exiting over a pending copy. An arrive-on or `complete_tx` meeting a word no `init` touched sometimes faults the launch. When it does not, it reads stale. The question rows, with the init, did neither in 77.6M trials per build.

**SASS** (`outputs/audit.txt` for sm_103a, `outputs/audit-sm90a.txt` for sm_90a, `audit.py`; `sass-excerpts.txt`, the init to the copy for every question kernel).
- **Every build holds the hand-off on the init, for both machines.** The init is `SYNCS.EXCH.64` (uniform address), or under 12.9 and 13.0 at Q = 0 for sm_103a an `STS.64` with `FENCE.VIEW.ASYNC.S; SYNCS.CCTL.IVALL` (a per-lane address).
- `same`: the `SYNCS.ARRIVE.TRANS64` of `arrive.expect_tx` waits on the init's (or the IVALL's) scoreboard, and `UBLKCP` follows it.
- `other`: the `BAR.SYNC.DEFER_BLOCKING 0x1, 0x40` waits on it, or a `@!P0 NOP` just before it does (12.9, 13.0).
- So on both machines the order is the compiler's (CO), as T1462 found on the B300 for `cp.async`.

**What it shows and what it cannot.** On the B300, as compiled by every ptxas, an init right before the same thread's `arrive.expect_tx` and bulk copy, or before another warp's after `fence.mbarrier_init` and `bar.sync`, was never overtaken. The SASS shows why: the next hand-off waits on the init. The zero says nothing about hardware's own order. The calibrations show what an arrive-on meeting a non-barrier word does on this machine: a stale read or a launch fault. On the H200 the same SASS shape is expected (sm_90a, every ptxas `held`). An H200 run would show whether the machine behaves alike there, as compiled.

**Caveats.** B300 only for runs. GPU 7 also carried another process: 26 GB and idle when the counted run began (`outputs/gpu-133625.txt`), 50.7 GB at 100% for run a's full run and runs b and c. The calibrations' firing in the counted run is a fault, not a count, so the question rows' zeros are calibrated only in that sense. Their stale-read form fired in run a's smoke, a different process on a lightly loaded GPU.

**Files.**
- `outputs/run-<build>.txt`, `gpu-133625.txt`, `bus.txt`, `jitsass.txt`, `audit.txt`, `audit-sm90a.txt`, `build.txt`, `build-sm90a.txt`.
- `outputs/earlier/run-{a,b,c,d}/`: the earlier versions' run files.
- `sass-excerpts.txt` and `sha256.txt`.

Raw outputs are in `<hw-outputs>/t1488/` (`SHA256SUMS`). To rerun: `hardware/tests/init-bulk/run.sh build OUT`, then `run.sh run OUT GPU 256`; on the H200 `ARCH=90a`, as `hardware/tests/h200-owed/run.sh` does.
