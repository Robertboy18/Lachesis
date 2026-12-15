# T1483 (B300): a remote relaxed `.cta` mbarrier arrive behind a cluster-scope release fence, the owner waiting `.acquire.cluster`: no stale read, but every arrive is the same instruction at either scope and the fence drains the store (CO)

**Question.** A thread A stores data, executes `fence.release.cluster` (or `fence.acq_rel.cluster`, or `fence.release.sync_restrict::shared::cta.cluster`), then arrives `.relaxed.cta` on a count-one mbarrier in another CTA of its cluster (through `mapa`, `.shared::cluster`), completing the phase. The barrier's owner C waits with `mbarrier.try_wait.parity.acquire.cluster` and reads the data. Does C always see A's store? PTX: the fence and the wait cover each other, but the arrive's scope `.cta` does not include C's thread, so the arrive and the wait are not morally strong ([S:7099–7108](../../../reference/ptx-isa-9.4.txt#L7099)) and no release pattern reaches the wait ([S:7247–7257](../../../reference/ptx-isa-9.4.txt#L7247), [S:7278–7280](../../../reference/ptx-isa-9.4.txt#L7278)); the arrive is relaxed, so the phase rule gives nothing ([S:29956–29965](../../../reference/ptx-isa-9.4.txt#L29956)). PTX calls the read a data race; form U (observation without moral strength per hop) would synchronize the fence with the wait. `litmus/mbarrier/remote-cta-arrive-after-cluster-release-fence` is this program with A's data store weak (`st.global`); its note said no record had run the shape. The `fr_cta_g` rows run it with `st.relaxed.cluster.global` (below), the `fr_cta_s` and `fr_cta_a` rows with shared data.

**Result.** No question row read stale, in two placements, five ptxas builds and the driver's JIT (14.8M trials per row and build with A on the peer SM of C's TPC, 6.6M with A on another TPC). The no-fence calibrations, the same rows without A's fence, were stale in up to 14,798,854 of 14,800,000 trials offline and 14,800,000 of 14,800,000 under the JIT, in the same processes. But the zero separates nothing: a `.relaxed.cta` and a `.relaxed.cluster` remote arrive are both `SYNCS.ARRIVE.TRANS64.RED.A1T0`, so in every build each `.cta` question row with a `.cluster` control, which PTX grants (`fr`, `fx`), is that control instruction for instruction, and the `fa` rows, which have no control, arrive with the same instruction after the `fr` fence plus a `CCTL.IVALL`; and A's fence completes its store before the arrive issues. Status: HW0 cal. for the `g_f1` and `s_f1` rows in both placements and the `s_f0` and `a_f1` rows in c2; the `g_f0` and `a_f0` rows uncalibrated (their calibrations never fired); CO; B only.

**Program.** [`hardware/tests/fence-cta-arrive/`](../../tests/fence-cta-arrive/test.cu) ([build](../../tests/fence-cta-arrive/build.sh), [run](../../tests/fence-cta-arrive/run.sh), [SASS audit](../../tests/fence-cta-arrive/audit.py)), adapted from T1460's harness. C is rank 0, warp 0, lane 0 and owns FULL, a count-one barrier in rank 0; A is lane 0 of warp 0 of rank `CLUSTER−1`. Each CTA has 288 threads and dynamic shared memory near the per-SM maximum (one CTA per SM). Trial i: C arrives relaxed on SIG_A (a count-one barrier in A's CTA), so A never runs ahead of what C has observed; C waits on FULL's parity i & 1 with `.acquire.cluster` and reads; A waits on SIG_A, stores v = i + 1, runs the row's fence and arrives on FULL. C counts a read below v as stale and above it as `other`. Every wait is bounded at 2^20 polls (`aborts`). Rows are template instantiations; no device-side switch precedes a probe.

- **Fence (F).** `fn` none (calibration); `fr` `fence.release.cluster`; `fa` `fence.acq_rel.cluster`; `fx` `fence.release.sync_restrict::shared::cta.cluster` (data `a` only); `ar` no fence, the arrive `.release.cluster` (PTX's phase rule grants it).
- **Arrive scope.** `cta`: `mbarrier.arrive.relaxed.cta.shared::cluster.b64` (the question); `clu`: `.relaxed.cluster` (with a fence, PTX grants the order: control).
- **Data (D).** `g`: a global word per cluster, A's `st.relaxed.cluster.global` (as T1460: ptxas sinks a weak `st.global` past a relaxed remote arrive), C's weak `ld.global`; `s`: a word of C's shared memory, A's `st.shared::cluster`, C's `ld.shared`; `a`: a word of A's own shared memory, A's `st.shared`, C's `ld.shared::cluster`.
- **Flood.** `f1`: warps 3–8 of A's CTA store continuously into C's CTA with `st.shared::cluster` (T370's); `f0`: none. Each flood lane stores to one address, and ptxas keeps 15 of the 64 unrolled stores; the `f1` calibrations fire regardless.

## Run

Offline builds: December 10, 2026, 03:47–03:50 EST, GPU 3 of our B300 node (eight B300 SXM6 AC, driver 620.70.10; the board showed GPU 3 free of bookings, but at the start `nvidia-smi` showed another tenant's 96,370 MiB on it at 100% utilization, so the rows ran beside unknown load), board entry `user-20261210-034727-small-litmus-kernels-ordering-` (backfill, [board.log](outputs/board.log)), exit 0 for every build. The probe printed `device=NVIDIA B300 SXM6 AC sm_count=148 cc=10.3 driver=13050`. Builds, `-O3 -arch=sm_103a`: `Build cuda_13.3.r13.3/compiler.38244171_0`, `cuda_13.2…37668154_0`, `cuda_13.1…37061995_0`, `cuda_13.0…36424714_0`, `cuda_12.9…36037853_0`; one binary per build served both placements.

```sh
export ITERS=100000 LAUNCHES=2
CLUSTER=2 OUT=<dir> hardware/tests/fence-cta-arrive/run.sh    # c2: 74 clusters, A in rank 1
CLUSTER=4 OUT=<dir> hardware/tests/fence-cta-arrive/run.sh    # c4: 33 clusters, A in rank 3
```

Driver's JIT: 04:05–04:06 EST, GPU 4 (board entry `user-20261210-040456-small-litmus-kernels-ordering-`, backfill, exit 0): the 13.3 binary rerun in both placements with `CUDA_FORCE_PTX_JIT=1 CUDA_CACHE_DISABLE=1`, so the driver compiles the embedded PTX at load ([jit-run.sh](outputs/jit/jit-run.sh)); [`jitsass`](../../tests/relay-scope/jitsass.c) compiled the same PTX with the driver's `cuLink*` for its SASS ([audit](outputs/jit/audit.txt), `outputs/jit/test.sass.xz`). The binary embeds PTX for `sm_103` and `sm_103a`; both JIT to the same instructions.

**Placement.** c2: A sat on the peer SM of C's TPC in every cluster and launch (`same_tpc` 148 of 148). c4: never on C's TPC (`same_tpc` 0). No row of any run had an abort or an `other` read.

## SASS

[`audit.py`](../../tests/fence-cta-arrive/audit.py) prints, per row, A's data store, the ordering instructions between it and A's arrive on FULL, and what follows C's waits ([audits](outputs/c2-13.3/audit.txt); all five builds give the same structure, addresses aside). In every build and the JIT:

- **Question equals control.** Every `.cta` row with a `.cluster` twin is its twin's kernel, instruction for instruction once constants are masked (14 of 14 pairs per build and in the JIT's SASS: the 8 `fr` and `fx` question rows and the 6 `fn` calibrations): both arrives are `SYNCS.ARRIVE.TRANS64.RED.A1T0`. The 6 `fa` question rows have no `.cluster` twin (`test.cu` has no `fa_clu` rows); their arrive is the same instruction.
- **A.** `fn`: the store, then the arrive. `fr` and `ar`: the store, `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR`, the arrive. `fa`: the same with `CCTL.IVALL` after `CGAERRBAR`. `fx`: `STS; MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`, then the arrive, with no `MEMBAR.ALL.GPU`; where its calibration fired (`fn_cta_a_f1`, c2) A's own-CTA store was never stale, so this sequence or the arrive completes the `STS` first; which one is not shown. The `g` store is `STG.E.STRONG.GPU`, the `s` store `ST.E`, the `a` store `STS`.
- **C.** Each `.acquire.cluster` wait on FULL is a `SYNCS.PHASECHK.TRANS64.TRYWAIT` followed by `@P0 CCTL.IVALL`.

Excerpts, encodings dropped, are in [sass-excerpts.txt](sass-excerpts.txt); the full SASS of the 13.3 and 12.9 builds is in `outputs/c2-13.3/test.sass.xz` and `outputs/c2-12.9/test.sass.xz`.

## Rows and counts

Stale reads per row, the range over the five offline builds ([c2 outputs](outputs/c2-13.3/run.out), [c4 outputs](outputs/c4-13.3/run.out), the other builds beside them), then the JIT's ([c2](outputs/jit/run-c2.out), [c4](outputs/jit/run-c4.out)). Trials per row and build: c2 14,800,000; c4 6,600,000.

| rows | role | c2 | c4 | JIT c2 | JIT c4 |
| --- | --- | ---: | ---: | ---: | ---: |
| `fr_cta_*`, `fa_cta_*` (`g`, `s`, `a`; `f0`, `f1`), `fx_cta_a_f0`, `fx_cta_a_f1` | question | 0 | 0 | 0 | 0 |
| `fr_clu_*`, `ar_clu_*`, `fx_clu_a_*` | control (PTX grants) | 0 | 0 | 0 | 0 |
| `fn_cta_g_f1` | calibration | 14,797,997–14,798,099 | 5,054,418–5,093,846 | 14,799,999 | 5,000,299 |
| `fn_clu_g_f1` | calibration | 14,798,045–14,798,121 | 5,054,849–5,092,082 | 14,800,000 | 4,999,930 |
| `fn_cta_s_f1` | calibration | 14,798,736–14,798,854 | 6,575,947–6,578,990 | 14,800,000 | 6,580,822 |
| `fn_clu_s_f1` | calibration | 14,798,668–14,798,782 | 6,575,821–6,578,935 | 14,800,000 | 6,580,446 |
| `fn_cta_s_f0` | calibration | 1,127,419–1,617,292 | 0 | 1,284,057 | 0 |
| `fn_clu_s_f0` | calibration | 1,127,433–1,616,900 | 0 | 1,284,066 | 0 |
| `fn_cta_a_f1` | calibration | 1,216,986–1,629,310 | 0 | 1,190,477 | 0 |
| `fn_clu_a_f1` | calibration | 1,218,418–1,629,085 | 0 | 1,192,627 | 0 |
| `fn_cta_g_f0`, `fn_clu_g_f0`, `fn_cta_a_f0`, `fn_clu_a_f0` | calibration | 0 | 0 | 0 | 0 |

## What the zero shows

- **Compiled order.** With a cluster-scope release fence, A's store is performed before its arrive issues (`MEMBAR.ALL.GPU` and the error barriers drain it; after the restricted fence, its `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` or the arrive completes the `STS`, as the SASS bullet says), and C's acquire invalidates its L1. Every observer of the phase then reads the store, whatever the arrive's scope; the arrive's scope never reaches the machine code. So the zero is the writer's drain, as T1460 found for the mbarrier relay ("the release drains at its source"), and it cannot separate PTX's reading (a race) from form U's (synchronized). None of the release spellings measured here (`fence.release.cluster`, `fence.acq_rel.cluster`, the restricted fence, `mbarrier.arrive.release.cluster`) left the store in flight at the arrive on sm_103a.
- **Calibrations.** The `f1` calibrations of `g` and `s` fire in both placements; those of `a` and the `f0` calibration of `s` only on the TPC-peer placement. A question row is calibrated where its own data and flood calibrate in the same placement.
- **Caveats.** B300 only (H200 and A100 out of reach: the H200 has `sm_90a` clusters and could run it unchanged; the A100 has no clusters). One shape: a count-one barrier, one arrival per phase. The JIT ran the 13.3 front end's PTX only.
