# T1460 (cross-phase, B300) — an acquiring wait on phase 1 never read stale what a phase-0 release arrive published, relayed only by another thread's relaxed arrive; the release drains at its source, so the zero separates no reading

**Question.** Thread A stores x and makes a release arrive completing phase 0 of a count-one mbarrier F; thread B, later, makes a relaxed arrive completing phase 1; thread C's acquiring wait on phase 1 returns true and C reads x. Does C always see A's store? PTX's mbarrier text grants an acquiring wait only what the completed phase's own releasing arrivals released ([S:29956–29961](../../../reference/ptx-isa-9.4.txt#L29956)); its observation order relays a write to a read through atomic operations ([S:7247–7257](../../../reference/ptx-isa-9.4.txt#L7247)), but an atomic operation is an `atom` or `red` instruction ([S:6895–6905](../../../reference/ptx-isa-9.4.txt#L6895)), so reading B's arrive as an atomic read-modify-write on F, which would carry A's release to C, goes beyond the text.

**Result.** In two-CTA and four-CTA clusters, under ptxas 13.3 and 12.9, every cross-phase question row read 0 stale values: 74M trials per row and build with A on the peer SM of C's TPC, 33M with A on another TPC. That holds for DSMEM and global data, with and without T370's store flood, and for five shapes of the relay, including a relay arrive whose scope misses A and the release spelled as a fence. The same rows with A's arrive relaxed were stale in up to 99.7% of trials under the flood, in the same processes. But A's `.release.cluster` remote arrive lowers to `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` before its `SYNCS.ARRIVE`, so x is performed before phase 0 can complete. Every observer of any later phase then reads it fresh, unless the observer's own L1 holds an old copy, which C's acquire invalidates (`CCTL.IVALL`). The zero is compiler-ordered and separates neither reading. In one CTA, `.release.cta` and `.relaxed.cta` arrives are one instruction and nothing went stale, the calibrations included (uncalibrated by construction, as in T864). T1436's stale reads do not bear on the question: its phase-1 wait used parity 1 of a fresh barrier, which answers true at once ([decided.md](../../ledger/decided.md), mbarrier objects).

**Prior records.** T083b and T740 ran the CTA-pair chain with an asynchronous or plain relay ([async-chains.md](../../index/async-chains.md)): CHAIN 0, and CHAIN_RLX, with no acquire anywhere, 0 too, for the same drain. T864 found the CTA-local chain and its calibration one binary. T1169 found the `.acquire.cluster` zero not discriminating. T1460 adds four things: the brief's own shape with a real phase-1 wait; a shape (`qb`) whose litmus form separates PTX's phase rule from the atomic reading under PTX's definitions; the relay's calibrations in the same processes; and a placement across TPCs.

## Probe

[Source](../../tests/cross-phase/test.cu) · [build](../../tests/cross-phase/build.sh) · [run](../../tests/cross-phase/run.sh) · [SASS audit](../../tests/cross-phase/audit.py) · [table](../../tests/cross-phase/report.py). Rows are template instantiations; there is no device-side switch before a probe. Each CTA has 288 threads and dynamic shared memory near the per-SM maximum, so there is one CTA per SM.

**Roles.** C is rank 0 warp 0 lane 0 and B rank 0 warp 1 lane 0. A is lane 0 of warp 0 of rank `CLUSTER−1` in `x_` rows ("remote"), or rank 0 warp 2 in `l_` rows (one CTA). F is a count-one barrier in rank 0. Trial i completes F's phases 2i (parity 0) and 2i+1 (parity 1), so every parity wait names a real phase of the trial, never the fresh barrier's phase −1. Count-one barriers SIG_A (A's CTA) and SIG_B (rank 0) carry C's relaxed start signals to A and B once per trial, so neither runs ahead of what C has observed. SIG_C (rank 0) carries B's signal to C in `qa` and `qb`.

**Each trial.** A waits SIG_A, stores x = i + 1 and arrives on F: `mbarrier.arrive.release.cluster.shared::cluster` in `x_` rows, `.release.cta` locally in `l_` rows, `.relaxed` in the calibrations. B waits SIG_B and arrives relaxed on F, at the row's scope. C counts a read below i + 1 as `stale`; a read above it counts as `other`, which must be 0. Every wait is bounded at 2^20 polls; a timeout ends the thread's trials and is counted (`aborts`, row void).

| shape | phases 2i, 2i+1 | C's program per trial (B's where it differs) | role |
| --- | --- | --- | --- |
| `q` | A, B | signal A; wait parity 0 relaxed; signal B; wait parity 1 **acquire**; read | the brief's question |
| `qa` | A, B | signal A and B; B waits parity 0 acquire, arrives relaxed on F, then relaxed on SIG_C; C acquires SIG_C, then parity 1; read | acquiring waits only (the front end refuses relaxed waits, D113) |
| `qb` | A, B | as `qa`, but B's parity-0 wait is `.acquire.cta`, whose scope misses A, so it does not synchronize with A's arrive ([S:7099–7104](../../../reference/ptx-isa-9.4.txt#L7099)); B's signal is `.release.cluster`, so C's acquire of SIG_C makes C's parity-1 wait read B's arrive, never the fresh barrier | the shape whose litmus form separates the readings: only a relay through B's relaxed arrive gives C A's store |
| `qc` | A, B | as `qb` with B's arrive on F `.relaxed.cta`, whose scope misses A | relay scope: read as an atomic operation it relays nothing in PTX (not morally strong with A's arrive); a rule granting any later phase still relays |
| `qf` | A, B | as `qb` with A's release spelled `fence.acq_rel.cluster` then a relaxed remote arrive | release spelling |
| `qr` | A, B | as `q` with the parity-1 wait relaxed | no acquire anywhere (T740's CHAIN_RLX) |
| `ql` | A, B | as `q`, A arriving relaxed before its store | window at the chain's length (T740's LATE) |
| `d` | A, B | signal A; wait parity 0 **acquire**; read; then phase 1 relaxed | control: PTX grants it (A's own phase) |
| `p1` | B, A | B completes phase 0, A phase 1; C acquires parity 1; read | control: PTX grants it (A's release completes the acquired phase) |
| `e` | A, B | read before any wait | detector check |

The calibration of `q`, `qa`, `qb`, `qc`, `d` and `p1` is the same row with A's arrive relaxed (`…cal`). `qf`'s calibration is `qbcal`'s binary, which `qccal` repeats. `ql` is relaxed.

- **Data.** `g` is a global word per cluster, 1 KiB apart. A stores it with `st.relaxed.cluster.global` (`.cta` in `l_` rows), because ptxas 12.9 and 13.3 issue a weak `st.global` after a relaxed remote arrive, which would open the calibration by compilation. C reads it with a weak `ld.global.u32`. `s` is a word of rank 0's shared memory, stored by `st.shared::cluster` (`st.shared` in `l_` rows) and read by `ld.shared.u32`.
- **Floods.** Warps 3–8 of A's CTA flood until A finishes. `f0` is no flood. `f1` is T370's flood: continuous `st.shared::cluster` stores into C's CTA, or into rank 1 in `l_` rows. `f2` (`l_` rows only) is coalesced `st.global` streams.

## Run

December 5, 2026, 16:41–17:07 EST, on GPU 7 of our B300 node (eight B300 SXM6 AC; the board showed GPU 7 idle and unbooked), through the agent board. The entries were user-20261205-164138 (pass 1, two-CTA clusters), -164300 (pass 1, four-CTA clusters), -164929 (pass 2), -165429 (`qb`) and -170438 (`qc`, `qf`), all exit 0. GPU 6 was at 100% for another user throughout. The probe printed `device=NVIDIA B300 SXM6 AC sm_count=148 cc=10.3 driver=13040`, driver 615.71.10. ptxas: `Build cuda_13.3.r13.3/compiler.38244171_0` and `Build cuda_12.9.r12.9/compiler.36037853_0`, `-O3 -arch=sm_103a`.

```sh
CUDA_VISIBLE_DEVICES=7 OUT=<dir> LAUNCHES=2  hardware/tests/cross-phase/run.sh            # pass 1, CLUSTER=2 (all 110 rows)
CUDA_VISIBLE_DEVICES=7 OUT=<dir> LAUNCHES=2  CLUSTER=4 hardware/tests/cross-phase/run.sh x_   # pass 1, CLUSTER=4
# pass 2: the same with LAUNCHES=10; qb: LAUNCHES=10 ... run.sh x_qb; qc, qf: LAUNCHES=10 ... run.sh x_qc x_qf; each CLUSTER=2 and 4 (each launch 100,000 trials per cluster)
```

**Placement.** With CLUSTER=2, all 74 clusters fit and the two ranks sat on SMs 2k and 2k+1 (`same_tpc` in every cluster and launch; `same_sm` 0). With CLUSTER=4, A sat in rank 3, never on C's TPC (`same_tpc` 0), and 33 clusters fit. No row of any run had an abort or an `other` read.

**Binaries.** Pass 2 reran pass 1's binaries (SASS identical). The `qb` pass used a binary that adds the `qb` rows, and the `qc`/`qf` pass one that adds those; the prefix `x_qc` also reran `x_qcal`. `qc`'s kernels are instruction for instruction `qb`'s, in all eight row pairs under both ptxas versions: a `.relaxed.cta` and a `.relaxed.cluster` local arrive are one `SYNCS.ARRIVE.TRANS64.A1T0`. In each pass, the two-CTA and four-CTA runs used one binary per ptxas.

## SASS

`audit.py` checks every row in each binary and passes all of them: 110 rows in passes 1 and 2, 118 in `qb`, 130 in `qc`/`qf`, under 13.3 and 12.9 ([audits](pass1-c2/13.3/audit.txt)). It was calibrated on a build with A's weak `st.global`, where it fails the nine rows whose store ptxas put after the arrive. The checks are:

- **A.** The store is issued before the arrive, except in `ql`. A release arrive in an `x_` row has `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR` between store and arrive; relaxed and `l_` rows have nothing between them.
- **C.** Every acquiring wait in an `x_` row is followed by `@P0 CCTL.IVALL`; relaxed and `.cta` waits have none.
- **Load.** C's load follows the wait the shape names.
- **`qb`.** B's `.acquire.cta` wait has no `CCTL`, and its `.release.cluster` arrive on SIG_C is preceded by the same four-instruction drain.

Under ptxas 13.3 ([`qb` SASS](qb-c2/13.3/test.sass.xz)), in `x_qb_s_f0`:

- **A.** `ST.E` at `0e10`, the drain at `0e20`–`0e50`, `SYNCS.ARRIVE.TRANS64.RED.A1T0` at `0e60`.
- **B.** `SYNCS.PHASECHK.TRANS64.TRYWAIT` at `0a10` (no `CCTL`), the arrive on F at `0af0`, the drain at `0b00`–`0b30`, the arrive on SIG_C at `0b40`.
- **C.** The SIG_C wait at `04b0` with `@P0 CCTL.IVALL` at `04c0`, the F wait at `0580` with `@P0 CCTL.IVALL` at `0590`, `LDS` at `0660`.

`x_qbcal_s_f0` is the same except that A's `ST.E` is followed directly by its arrive. In `x_qf_s_f0` ([`qc`/`qf` SASS](qcf-c2/13.3/test.sass.xz)), A's `fence.acq_rel.cluster` lowers to `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; CCTL.IVALL` (`0e00`–`0e40`), between `ST.E` at `0df0` and the relaxed `SYNCS.ARRIVE.TRANS64.RED.A1T0` at `0e60`. In one CTA, `l_q_s_f0` and `l_qcal_s_f0` are the same instruction sequence (`STS` at `0bf0`, `SYNCS.ARRIVE.TRANS64.A1T0` at `0c00`, [pass 1 SASS](pass1-c2/13.3/test.sass.xz)), as are the `.acquire.cta` and relaxed waits.

## Rows and counts

Stale reads per row. Columns are pass (P1, P2), placement (c2: A on the peer SM of C's TPC; c4: A on another TPC) and ptxas. Each launch ran 100,000 trials per cluster ([pass 1](pass1-c2/13.3/run.out), [pass 2](pass2-c2/13.3/run.out), [four-CTA pass 1](pass1-c4/13.3/run.out); the 12.9 files beside them).

| row | role | P1 c2 13.3 | P1 c2 12.9 | P1 c4 13.3 | P1 c4 12.9 | P2 c2 13.3 | P2 c2 12.9 | P2 c4 13.3 | P2 c4 12.9 |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| trials per row | | 14.8M | 14.8M | 6.6M | 6.6M | 74M | 74M | 33M | 33M |
| `x_q_s_f1` | question | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qcal_s_f1` | calibration of q | 14,556,311 | 14,753,392 | 552,859 | 683,984 | 72,772,922 | 73,769,460 | 2,766,653 | 3,419,016 |
| `x_qa_s_f1` | question, acquiring waits | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qacal_s_f1` | calibration of qa | 13,873,086 | 14,670,590 | 401,306 | 838,207 | 69,281,002 | 73,332,739 | 2,006,821 | 4,186,768 |
| `x_qr_s_f1` | q with no acquire | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_ql_s_f1` | late store, relaxed | 14,799,915 | 14,779,800 | 1,820,384 | 2,115,236 | 73,999,659 | 73,896,494 | 9,107,441 | 10,587,830 |
| `x_d_s_f1` | control: acquire phase 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_dcal_s_f1` | calibration of d | 14,800,000 | 14,800,000 | 6,590,493 | 6,590,156 | 74,000,000 | 74,000,000 | 32,951,707 | 32,950,621 |
| `x_p1_s_f1` | control: A completes phase 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_p1cal_s_f1` | calibration of p1 | 14,800,000 | 14,800,000 | 6,584,166 | 6,584,977 | 74,000,000 | 74,000,000 | 32,920,490 | 32,924,486 |
| `x_e_s_f1` | read before waiting | 14,800,000 | 14,800,000 | 6,600,000 | 6,600,000 | 74,000,000 | 74,000,000 | 33,000,000 | 33,000,000 |
| `x_q_s_f0` | question | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qcal_s_f0` | calibration of q | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qa_s_f0` | question, acquiring waits | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qacal_s_f0` | calibration of qa | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qr_s_f0` | q with no acquire | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_ql_s_f0` | late store, relaxed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_d_s_f0` | control: acquire phase 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_dcal_s_f0` | calibration of d | 2,796,162 | 9,560,579 | 0 | 0 | 13,957,710 | 62,243,399 | 0 | 0 |
| `x_p1_s_f0` | control: A completes phase 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_p1cal_s_f0` | calibration of p1 | 1,277,018 | 100,121 | 0 | 0 | 6,598,672 | 1,319 | 0 | 0 |
| `x_e_s_f0` | read before waiting | 14,800,000 | 14,800,000 | 6,600,000 | 6,600,000 | 74,000,000 | 74,000,000 | 33,000,000 | 33,000,000 |
| `x_q_g_f1` | question | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qcal_g_f1` | calibration of q | 8,815,330 | 9,938,890 | 0 | 176,762 | 44,014,276 | 49,686,844 | 0 | 891,245 |
| `x_qa_g_f1` | question, acquiring waits | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qacal_g_f1` | calibration of qa | 4,525,144 | 7,560,502 | 5 | 2,302 | 22,652,882 | 37,801,725 | 31 | 11,163 |
| `x_qr_g_f1` | q with no acquire | 14,799,852 | 14,799,852 | 6,599,934 | 6,599,934 | 73,999,260 | 73,999,260 | 32,999,670 | 32,999,670 |
| `x_ql_g_f1` | late store, relaxed | 10,104,727 | 11,071,075 | 2,414 | 272,030 | 50,405,862 | 55,347,040 | 12,438 | 1,358,915 |
| `x_d_g_f1` | control: acquire phase 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_dcal_g_f1` | calibration of d | 14,799,998 | 14,800,000 | 5,011,248 | 5,003,357 | 73,999,997 | 74,000,000 | 25,058,902 | 25,025,239 |
| `x_p1_g_f1` | control: A completes phase 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_p1cal_g_f1` | calibration of p1 | 14,800,000 | 14,800,000 | 4,826,334 | 4,818,275 | 74,000,000 | 74,000,000 | 24,138,913 | 24,093,186 |
| `x_e_g_f1` | read before waiting | 14,800,000 | 14,800,000 | 6,600,000 | 6,600,000 | 74,000,000 | 74,000,000 | 33,000,000 | 33,000,000 |
| `x_q_g_f0` | question | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qcal_g_f0` | calibration of q | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qa_g_f0` | question, acquiring waits | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qacal_g_f0` | calibration of qa | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_qr_g_f0` | q with no acquire | 14,799,852 | 14,799,852 | 6,599,934 | 6,599,934 | 73,999,260 | 73,999,260 | 32,999,670 | 32,999,670 |
| `x_ql_g_f0` | late store, relaxed | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_d_g_f0` | control: acquire phase 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_dcal_g_f0` | calibration of d | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_p1_g_f0` | control: A completes phase 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_p1cal_g_f0` | calibration of p1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| `x_e_g_f0` | read before waiting | 14,800,000 | 14,800,000 | 6,600,000 | 6,600,000 | 74,000,000 | 74,000,000 | 33,000,000 | 33,000,000 |

The `qb` pass ran 10 launches per row ([run](qb-c2/13.3/run.out), [four-CTA run](qb-c4/13.3/run.out)):

| row | c2 13.3 | c2 12.9 | c4 13.3 | c4 12.9 |
| --- | ---: | ---: | ---: | ---: |
| trials per row | 74M | 74M | 33M | 33M |
| `x_qb_s_f1` | 0 | 0 | 0 | 0 |
| `x_qbcal_s_f1` | 31,166,840 | 47,662,304 | 822 | 3,982 |
| `x_qb_s_f0` | 0 | 0 | 0 | 0 |
| `x_qbcal_s_f0` | 0 | 0 | 0 | 0 |
| `x_qb_g_f1` | 0 | 0 | 0 | 0 |
| `x_qbcal_g_f1` | 0 | 0 | 0 | 0 |
| `x_qb_g_f0` | 0 | 0 | 0 | 0 |
| `x_qbcal_g_f0` | 0 | 0 | 0 | 0 |

The `qc`/`qf` pass ran 10 launches per row ([run](qcf-c2/13.3/run.out), [four-CTA run](qcf-c4/13.3/run.out)). It also reran `x_qcal`: DSMEM f1 73,104,479, 73,772,027, 2,764,898 and 3,422,855; global f1 44,109,529, 49,676,210, 0 and 893,856; 0 without the flood.

| row | c2 13.3 | c2 12.9 | c4 13.3 | c4 12.9 |
| --- | ---: | ---: | ---: | ---: |
| trials per row | 74M | 74M | 33M | 33M |
| `x_qc_s_f1` | 0 | 0 | 0 | 0 |
| `x_qccal_s_f1` | 31,158,647 | 47,658,714 | 796 | 4,042 |
| `x_qf_s_f1` | 0 | 0 | 0 | 0 |
| `x_qc_s_f0`, `x_qccal_s_f0`, `x_qf_s_f0` | 0 | 0 | 0 | 0 |
| `x_qc_g_f1`, `x_qccal_g_f1`, `x_qf_g_f1` | 0 | 0 | 0 | 0 |
| `x_qc_g_f0`, `x_qccal_g_f0`, `x_qf_g_f0` | 0 | 0 | 0 | 0 |

**One CTA** (`l_` rows, two-CTA launches, passes 1 and 2, both builds). Every one of the 60 `l_` rows other than `e` read 0 stale, with 14.8M trials in pass 1 and 74M in pass 2: the questions, controls and calibrations, the late store `l_ql` and all three floods. The `e` rows read stale in 99.0–100% of trials.

## Reading

- **Cross-phase question, cluster** (`q`, `qa`, `qb`, `qc`, `qf`). C never read A's x stale, in any shape, placement, flood or build. The controls PTX grants (`d`, `p1`) read 0 too. Under the flood, the same chain with a relaxed first link read stale in every placement and build for DSMEM data (`qcal`, `qacal`, `qbcal`, `qccal`), and in the two-CTA placement for global data (`qcal`, `qacal`). So the detector sees old values at the chain's length; `ql`, where A's relaxed arrive precedes its store, read stale in up to 100%.
- **Why the zero is compiled.** The release's drain performs A's store at GPU scope before A's arrive issues. No phase of F can follow A's arrive while x is still outstanding, so every later observation is fresh, however phase 1 is completed. The phase rule (S:29956–29961) permits a stale read here and the atomic reading forbids one; the compiled code forbids it either way. The zero is CO for the release rows and refutes neither reading, as in T740 and T083b. A delay-matched relaxed arrive was not run.
- **C's acquire for global data.** With no acquire anywhere (`qr`), global data was stale in every trial but the first of each cluster and launch (73,999,260 of 74M): C's weak load hit its own L1's old line. DSMEM data was never stale (0), since shared memory has no L1 copy. So for global data, C's acquiring wait's `CCTL.IVALL` is what refreshes C; T1169 showed the same for `.acquire.cta` against `.acquire.cluster`. The acquire's phase does not matter: `d` and `q` both read 0.
- **Relay scope and release spelling.** On the B300 the relay arrive's scope is not a distinction at all: `qc`'s `.relaxed.cta` relay is `qb`'s instruction, and both read 0. The fence spelling drains like the release arrive (`qf`, 0). Neither the scope conditions along a relay chain (the atomic reading) nor their absence (a rule granting any later phase) is refuted.
- **The `qb`, `qc` and `qf` global rows are uncalibrated.** `x_qbcal_g_f1` and `x_qccal_g_f1` read 0 in every build and placement. A likely cause, not measured, is B's own drain before its `.release.cluster` signal, which lengthens the chain.
- **Four-CTA placement.** A on another TPC closed most windows. The global calibrations of `q` and `qa` fired only rarely under ptxas 13.3 (`qcal_g` 0; `qacal_g` 5 and 31). The 12.9 builds and the DSMEM rows still fired.
- **One CTA.** A `.release.cta` arrive is the same bare `SYNCS.ARRIVE` as a relaxed one, and C's `.acquire.cta` wait has no `CCTL`. The question and its calibration are one machine program, and even the late store `l_ql` never read stale: the chain through B is longer than A's store takes in one SM. HW0 uncal.
- **T1436.** Its question row's phase-1 wait used parity 1 of a fresh barrier, which answers true before phase 0 completes. Its reader could read before A's store whatever any arrive carried, so its old reads (and its relaxed calibration's, equally) do not test the relay. Its index line claimed "cumulative observation is refuted"; that claim is withdrawn.

## Status

- **Cluster question rows** (`q`, `qa`, `qb`, `qc`, `qf`, DSMEM and global): CO by A's release drain; HW0 cal. as compiled. B only, ptxas 13.3 and 12.9, two placements. Calibrated in the same processes except `qb`, `qc` and `qf` global and, under 13.3, `q` global in four-CTA clusters (`qa` global 5 and 31). Not discriminating; delay not separated.
- **Calibrations** (`qcal`, `qacal`, `qbcal`, `qccal` DSMEM; `ql`; `dcal`, `p1cal`): HW+. A relaxed remote arrive completes a phase while the arriver's earlier DSMEM or global store is outstanding, and a reader of a later phase reads the old value (as T370 and T740's BARE).
- **`qr` global:** HW+. A weak global read after relaxed waits only returns the reader's L1 copy (as T1169).
- **One CTA:** HW0 uncal.; the release and relaxed rows are one program.
- **T1436:** inc. for the relay, its phase-1 wait answering on the fresh barrier.

## Open questions

- **A first link that does not drain.** No release form tried leaves A's store outstanding while it relays. On sm_103a the remote and local `.release.cluster` arrives and `fence.acq_rel.cluster` drain at their source, and the local `.release.cta` arrive is the relaxed instruction, so the cross-phase question cannot be separated on this machine as compiled (T740's open question stands). On the H200 the same chain drained too (T740, R101); T1460 did not run there.
- **Delay.** The relaxed rows lack a spin matched to the drain's length. Since the drain itself waits for the store, this bears on the mechanism, not on the as-compiled answer.
- **Global calibration in four-CTA clusters under 13.3** is rare (`qcal_g` 0; `qacal_g` 5 and 31 of 6.6M and 33M); the global calibrations of `qb` and `qc` never fired. A longer flood or a global-store flood in A's CTA might open them.
- **The model.** Litmus tests `litmus/mbarrier/cross-phase-relaxed-relay-dsmem.litmus` (`qb`, `unseen`) and `cross-phase-relaxed-first-link-dsmem-stale.litmus` (`qbcal`, `allowed`) carry the separating shape to the model. Both load through the front end. At this record's commit the runner answers `error` (`search gap ordering objects (some (Lachesis.Enum.Gap.work); …)`) on both, as on the suite's own `mbarrier/mp-arrive-release-wait-acquire-cta.litmus`, so the model's verdict is open.

## Files

`pass1-c2/`, `pass1-c4/`, `pass2-c2/`, `pass2-c4/`, `qb-c2/`, `qb-c4/`, `qcf-c2/` and `qcf-c4/` each hold, per ptxas version (`13.3/`, `12.9/`), `run.out` (with `nvidia-smi` before and after), `audit.txt`, `ptxas.version` and `gpu-samples.csv` (200 ms samples of the GPU in use).

- **SASS and PTX.** `test.sass.xz` and `test.ptx.xz` appear once per binary, in `pass1-c2/`, `qb-c2/` and `qcf-c2/`. The four-CTA runs and pass 2 used those binaries.
- **Board.** `board.log` holds each board entry's exit line.
- **Checksums.** `sha256.txt` lists the files.
