# T1485 (B300): an access queued before an mbarrier's releasing arrive completing phase 2t was never overtaken by, and never missed, an access made after an acquiring wait that observed only phase 2t+1, completed by a relaxed relay: HW0 cal. in one CTA (the machine decides), CO across CTAs (ptxas drains at a `.release.cluster` arrive)

**Question.** D-OBJ (`Lachesis/Model/Model.lean`, the departure above `Obs`) lets an acquiring mbarrier wait observe the object's whole history: a release arrival of phase 2t reaches a wait that observes phase 2t+1 through a relaxed arrival in between. PTX grants an acquiring `try_wait` only "memory accesses … requested prior, in program order, to mbarrier.arrive having release semantics during the completed phase" ([S:29956–29961](../../../reference/ptx-isa-9.4.txt#L29956)). Read per phase, A's access before its arrive in phase 2t and C's access after its acquire of phase 2t+1 race; under D-OBJ they do not. T1460 tested a store before the release and a load after the acquire across CTAs, where ptxas drains the store before the `.release.cluster` arrive (CO), and in one CTA without a firing calibration; T083 a one-CTA chain without a flood. This record adds:
- the other direction, A loading X and C storing it;
- one-CTA rows where A's access is queued behind a flood of its own warp's loads, so a calibration of the same shape fires;
- the self relay, where C itself completes phase 2t+1 with a relaxed arrive right after its relaxed wait saw phase 2t. This is the shape of the D-OBJ witness the model certifies across CTAs (`litmus/mbarrier`).

**Program** (`hardware/tests/mbar-phase/test.cu`, `run.sh`, `audit.py`, `drain.py`). 128 threads per CTA, all lanes live; 512 trials per CTA per launch, 256 launches. F is a count-one mbarrier in rank 0's shared memory, and trial t completes its phases 2t and 2t+1. Trial t writes v = launch × 512 + t + 1. In a trial of `kern<CL,D,DIR,Q,M>`:
- A (warp 0; warp 0 of rank 1 in a two-CTA cluster when CL = 1): every lane issues Q flood loads, then lane 0 accesses X, then runs `mbarrier.arrive.release.cta` (`.release.cluster`, remote, when CL = 1), completing phase 2t. The flood is `ld.global.cg` from a 128-byte line per lane (global X) or shared loads 8 bytes apart on one bank (shared X; over DSMEM in rank 0 when CL = 1). X's address adds bit 63 of a `%clock64` read taken after the flood (always 0), so X issues behind the flood. The flood's consumers start from a second `%clock64` read after the arrive and chain by multiply-add, so no consumer waits on the flood before X issues (run 3 only, below).
- C (rank 0, warp 2, lane 0): `try_wait.parity.relaxed.cta` on parity 0 (phase 2t observed), then a relaxed `.cta` flag store of v, then `try_wait.parity.acquire.cta` (`.acquire.cluster` when CL = 1) on parity 1, then its access of X.
- B (rank 0, warp 1, lane 0): polls the flag until it reads v, then `mbarrier.arrive.relaxed.cta` on F, completing phase 2t+1.
- `barrier.sync 2, 128` (a cluster barrier when CL = 1) ends the trial.

DIR 0 (`war`): A loads X and C stores v; A's load returning v is *overtaken*. DIR 1 (`raw`): A stores v and C loads X; a value below v is *stale*. Global X is a fresh 128-byte line per trial, eight regions taken in turn by launches; shared X is one word. Row names give CL (`cta`, `cl`), D (`dg`, `ds`), the direction and Q. Modes:
- `q`: the question, flood, then X, then the arrive;
- `cal_pre`: the calibration of the same shape, the arrive moved before the flood, so X issues after it;
- `cal_mid`: the arrive between the flood and X;
- `cal_spin`: the arrive, a 2,000-cycle spin, the flood, then X;
- `part`: as `q`, but C's acquire is on parity 0, A's own phase, which PTX grants, and C, not B, then completes phase 2t+1 with a relaxed arrive;
- `part_cal`: `part` with `cal_pre`'s order;
- `sq`, `scal_pre`, `scal_mid`, `scal_spin`: the self relay. C completes phase 2t+1 with its own `mbarrier.arrive.relaxed.cta` right after its relaxed wait saw phase 2t (no flag), then acquires parity 1 and accesses X; B idles. A acts as in `q`, `cal_pre`, `cal_mid` and `cal_spin`.

**Runs.** The one-CTA rows (`cta`) ran 296 CTAs, two per SM; the cluster rows (`cl`) ran 148 two-CTA clusters. So each row ran 38,797,312 trials (`cta`) or 19,398,656 (`cl`) per build. Six builds: ptxas 13.3 (V13.3.73), 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115) and 13.2 (V13.2.78) for `sm_103a`, and the driver JIT. The JIT built compute_103a PTX from nvcc 13.3, compiled by driver 620.70.10 (release 13.5). All ran on GPU 7 through `bus run` backfill.
- Run 3 (counted): 13:00–13:09 EST, entry `…-130033-…`, the source as committed with this record.
- Run 2: 12:50–12:55, entry `…-125020-…`, the B relay and the self relay.
- Run 1: 12:30–12:35, entry `…-123033-…`, the B relay only.

In runs 1 and 2 the flood's consumers were a plain xor chain, which ptxas hoisted above X. So in the `q`, `sq` and `part` kernels of the global rows and of `cl_ds_war`, every flood load was waited on before X issued, and X went out alone (`outputs/run*/drain.txt`: drained 64 of 64, or 16 of 16), while the calibrations kept their flood queued. Those cells are not calibrated by a calibration of the same shape, so runs 1 and 2 are kept as earlier versions. Every build of every run exited 0, with 0 *other* values and 0 timeouts in every row.

**Result.** Every question row (`q_*`, `sq_*`) and every participant row (`part_*`) gave 0 in every build of every run: 0 overtaken (or stale) in 38,797,312 trials per cell (`cta`) or 19,398,656 (`cl`). The same-shape calibrations in the same processes (run 3):

| row | 13.3 | 12.9 | 13.0 | 13.1 | 13.2 | JIT |
|---|---|---|---|---|---|---|
| `cal_pre_cta_ds_war_q64` | 38,796,898 | 38,797,123 | 38,797,144 | 38,796,888 | 38,796,885 | 38,796,943 |
| `cal_pre_cta_dg_war_q64` | 38,797,246 | 38,797,223 | 38,797,184 | 38,797,251 | 38,797,170 | 38,796,973 |
| `cal_pre_cta_ds_raw_q64` | 38,796,944 | 38,797,312 | 38,797,312 | 38,797,093 | 38,797,063 | 38,796,847 |
| `cal_pre_cta_dg_raw_q64` | 38,797,308 | 38,797,307 | 38,797,309 | 38,797,282 | 38,797,310 | 38,797,312 |
| `scal_pre_cta_*` (all four) | 38,797,312 | 38,797,312 | 38,797,312 | 38,797,312 | 38,797,312 | 38,797,312 |
| `cal_pre_cl_*`, `scal_pre_cl_*` (all eight) | 19,398,656 | 19,398,656 | 19,398,656 | 19,398,656 | 19,398,656 | 19,398,656 |
| `cal_mid_cta_dg_war_q64` | 157,243 | 160,193 | 156,740 | 156,332 | 157,699 | 149,505 |
| `scal_mid_cta_dg_war_q64` | 740,701 | 757,525 | 746,275 | 743,852 | 747,098 | 741,960 |
| `cal_mid_cta_dg_raw_q64` | 3,542 | 3,781 | 3,770 | 3,988 | 3,681 | 3,349 |
| `scal_mid_cta_ds_raw_q64` | 106,981 | 38,797,295 | 38,797,222 | 200,539 | 226,621 | 80,002 |
| `cal_mid_cta_ds_*`, `cal_mid_cl_ds_*`, `scal_mid_cl_ds_*` | 0–4 | 0 | 0 | 0–1 | 0 | 0–424 |

Every `cal_spin`, `scal_spin` and `part_cal` row fired in every build (19,395,311–19,398,656 of 19,398,656 across CTAs; all 38,797,312 in one CTA). `cal_mid` fired for global X across CTAs (6.5M–10.7M of 19.4M), where the `.release.cluster` arrive drains the flood first. `scal_mid_cta_ds_war_q64` fired only under 12.9 and 13.0 (11,689 and 21,150). The full tables are in `outputs/run3/run-<build>.txt`.

A zero counts as HW0 cal. where its build's `cal_pre` (or `scal_pre`) of the same configuration fired in the same process. That holds for every configuration in every build.

**SASS** (`sass-excerpts.txt`: every `q`, `cal_pre`, `part`, `sq` and `scal_pre` kernel of run 3 in every build; `outputs/run3/audit.txt`, `drain.txt`).
- **One CTA.** In every build, the JIT's included, A issues the flood, then X (`LDS`, `LDG.E`; `STS`, `STG.E`), then `SYNCS.ARRIVE.TRANS64.A1T0`, the `.release.cta` arrive, in the written order. No instruction from X to the arrive waits on X's scoreboard, and none is a fence. At most one flood load is waited on before X issues in any kernel of any build (`drain.txt`), so X sits behind the flood. C's access follows its acquiring `SYNCS.PHASECHK` loop within a few instructions, with no fence (read by hand under 13.3). The machine decides these rows.
- **Across CTAs.** The `.release.cluster` remote arrive lowers to `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; SYNCS.ARRIVE.TRANS64.RED.A1T0` in every build. The fences lie between X and the arrive, so X is performed before the arrive issues. These rows are compiled order (CO), as in T1460.

**What a zero shows and what it cannot.** On one B300, in six builds, in one CTA: an access of A's issued before its releasing arrive, still queued behind its warp's flood, was never overtaken by an access C made after acquiring the next phase. Nor did such an access ever miss that later access. Phase 2t+1 was completed by B's relaxed arrive after a relaxed flag, or by C's own relaxed arrive. The same access issued after the arrive was overtaken (or missed) in nearly every trial. So in one CTA the machine keeps the order D-OBJ grants, in both directions and with either relay.

The zero cannot separate D-OBJ's edge from a machine that performs (or holds) an access before a later arrive of its thread takes effect, and keeps the relay in order. The `part` rows, which PTX orders, gave the same zeros, presumably by the same mechanism. With shared X, `cal_mid` ≈ 0 shows the arrive queued behind the warp's earlier shared loads. With global X, a load issued just after the arrive was sometimes overtaken (`cal_mid`), while one issued just before it never was.

Across CTAs the zeros are ptxas's fences, not the machine's order. They say nothing about a `.release.cluster` arrive that a compiler leaves undrained. That is the shape the model certifies by D-OBJ across CTAs (the self relay, `sq_cl_*`).

What was tested is narrower than D-OBJ's class:
- count-one barriers, the immediately next phase, one relay arrive;
- `.cta` relaxed relays; `try_wait.parity` with its semantics spelled out, no suspend hint, in a bounded retry loop;
- one word of X.

No later phase's release reaching a wait on an earlier one was tested.

**Caveats.** B300 only, one GPU. GPU 7 also carried another process, using 37.6 GB and showing 100% utilization when run 3 began (`outputs/run3/gpu-130033.txt`); the board listed the GPU free. Run 1's bus log is shared with T1484's run 2 (one entry).

**Files.**
- `outputs/run3/`: `run-<build>.txt`, `gpu-130033.txt`, `bus.txt`, `jitsass.txt`, `audit.txt` and `drain.txt`, the last two covering all six builds.
- `outputs/run1/` and `outputs/run2/`: the same for the earlier versions.
- `outputs/build.txt`: run 3's nvcc lines and versions.
- `sass-excerpts.txt` and `sha256.txt`.

Raw outputs (binaries, full SASS, the JIT's PTX and cubin, and the sources of runs 1 and 2: `test.cu` as committed in b2234b163 and c9122ab02, just after each build) are in `<hw-outputs>/t1485/` on our B300 node (`SHA256SUMS`). To rerun: `hardware/tests/mbar-phase/run.sh build OUT`, then `run.sh run OUT GPU 256`. The H200 command is in `hardware/tests/h200-owed/run.sh`.
