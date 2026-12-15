# T1507 (B300): `cp.async.mbarrier.arrive`'s increment is never lost among other threads' arrivals on the same mbarrier, nor does it lose one of theirs: HW0 cal.

**Question.** Without `.noinc`, "the pending count of the mbarrier object is incremented by 1 prior to the asynchronous arrive-on operation" ([S:29758–29760](../../../reference/ptx-isa-9.4.txt#L29758)). Nothing in PTX makes that update atomic with another thread's `mbarrier.arrive`: PTX grants single-copy atomicity only between morally strong operations. The model makes every update of one mbarrier word atomic with every other, whatever its scope (D-C1, `Lachesis/SURFACE.md`). The records back D-C1 for native arrivals, `expect_tx`, `complete_tx` and commits (T069, T745, T810, T826; [mbarrier.md](../../index/mbarrier.md), line 5), but not for this increment. The litmus test `mbarrier/cp-async-weak-tx-vs-peer-arrive-clean` has the shape. Is the increment ever lost, or does it ever erase another thread's arrival, when a thread of the same CTA and a thread of a peer CTA of the cluster arrive on the same mbarrier at the same time?

**Lowering** (`audit.py`; `outputs/audit.txt`, `outputs/audit-sm100a-sm90a.txt`, `sass-excerpts.txt`). In every build (ptxas 12.9 and 13.0–13.3 for `sm_103a`; 13.3 and 12.9 for `sm_100a` and `sm_90a`), `cp.async.mbarrier.arrive.shared::cta.b64` compiles to `SYNCS.ARRIVE.TRANS64.RED.A0T1 RZ, [UR], RZ` (a reduction adding 0 arrivals and 1 to the transaction count) followed by `ARRIVES.LDGSTSBAR.64.TRANSCNT [UR]` (the transaction-count −1 when the thread's `LDGSTS` copies land). With `.noinc` it is `ARRIVES.LDGSTSBAR.64.ARVCNT [UR]`, an arrival when the copies land. So on the B300 the machine holds the phase open through the transaction count, not the pending arrival count PTX names. The increment is the same kind of SYNCS reduction as `expect_tx` (`…RED.A0TR`), which T745 and T810 found atomic. ptxas merges consecutive pairs on one barrier into one: eight unrolled pairs became one `A0T1` and one `TRANSCNT` after eight `LDGSTS`. So the test issues its pairs from a rolled loop with a runtime trip count, one pair per iteration in every build. On `sm_80` (`hardware/tests/cpasync-inc/micro80.cu`, ptxas 13.3 and 12.9) the increment is a warp-aggregated shared atomic: `VOTE.ALL`, `POPC`, then the leader's `ATOMS.ADD.S32 RZ, [mb+0x4], −n` on the word's upper half, then `ARRIVES.LDGSTSBAR.64` for each lane's arrive-on (`.noinc`: `ARRIVES.LDGSTSBAR.64` alone). Native arrives there are `ATOMS.ARRIVE.64` on the same word.

**Program** (`hardware/tests/cpasync-inc/test.cu`, `run.sh`, `audit.py`). Clusters of 2 CTAs (4 in `_cl4` rows), 128 threads per CTA, 4 CTAs per SM. CTA 0 owns one mbarrier B, initialised to E arrivals. In round k:
- the issuer (CTA 0, warp 0, lane 0; all 32 lanes in `_warp` rows) makes a token arrive P1, then 32 pairs, each a 4-byte `cp.async.ca.shared.global` and `cp.async.mbarrier.arrive.shared::cta.b64` on B with a 0–31 cycle spin after it, then a second token arrive P2;
- (a) lane 0 of CTA 0's warps 1–3 make 4 token arrives each, and (b) lane 0 of every warp of the peer CTAs make 4 remote arrives each (`mapa`), each after a 0–511 cycle spin;
- E = 2 + 12 (a) + 16 (CL − 1) (b);
- the arrive is `.release.cta`, `.relaxed.cta`, `.release.cluster` or `.relaxed.cluster` by row, or chosen per arrive in `mix` rows; rows `_a`, `_b` and `_ab` have (a), (b) or both;
- the issuer then waits for phase k (bounded) and, after one `fence.acq_rel.cluster`, writes go = k + 1 into every CTA of the cluster, its own last. (a) and (b) poll their copy before round k + 1, so no update of round k + 1 is made before phase k is complete.

**Detectors** (state words: an arrive's token holds the pending count before the update in bits 43–62 as 2^20 − pending, and the phase parity before it in bit 63, T1404):
- *stuck*: phase k is not complete within 2^27 cycles. This is how an arrival lost or a doubled increment shows;
- *early*: a token arrive of round k whose token shows phase k already complete;
- *drift*: after the last round and a cluster barrier, one more token arrive reads the next phase's pending count, which must be E;
- *txdebt*: E − 1 more arrivals then fail to complete that phase, so a nonzero transaction count carried over;
- *pend_bad*: a token's pending count outside 1 to E + 32 × issuers.

On this lowering, a lost increment leaves the transaction count one short. The phase then completes at its last arrival with a copy still in flight, or never. Either way the −1 carries over and shows as stuck (that round or later) or as txdebt. **Overlap**: P1's and P2's pending counts differ by one plus the number of other arrivals that landed on B between them, while the issuer's increments were being made (`overlap` sums them, `overlap_rounds` counts rounds with any).

**Calibrations**, one trial per cluster and launch, in a round chosen per cluster:
- `cal_txlost`: the issuer adds `mbarrier.complete_tx 1` after that round's pairs, the −1 of a lost `A0T1`;
- `cal_skip`: one arriver skips one arrive, so the phase must be stuck at that round;
- `cal_dup`: one arriver arrives once more;
- `cal_noinc`: the issuer's first pair of that round uses `.noinc`, an arrival without an increment.

Each must be caught in every trial.

**Runs.** December 11, 01:41–01:43 EST, GPU 6 (driver 620.70.10), backfill beside another user's processes: the 20 question rows of each of the six builds (ptxas 12.9 and 13.0–13.3, and nvcc 13.3's PTX through the driver's JIT), 8 launches of 4,096 rounds in each cluster; then the calibrations, one process for each of the filters `cal_txlost`, `cal_skip`, `cal_dup`, `cal_noinc_a` and `cal_noinc_b`, so a row that faults ends its process and the row after it does not run (`outputs/run-<build>.txt`). A first try at 01:37 ran everything in one process and stopped at its first row, `cal_noinc_ab`, with `cudaErrorLaunchFailure` in every build, so no question row ran in it (`outputs/first-try-13.3.txt`).

**Result.** Question rows, summed over the 20 rows and six builds: 1,076,625,408 rounds (1,018,429,440 without `q_alone`, which has no other arriver) and 267,061,297,152 updates of the barrier word, of which 22,612,147,456 were other threads' arrivals that landed between the issuer's two tokens, in 1,018,391,573 rounds. *Stuck* 0, *early* 0, *drift* 0, *txdebt* 0, *pend_bad* 0. No build and no row differs.

| Calibration | Builds that finished | Trials | Caught |
|---|---|---|---|
| `cal_txlost_ab` | 6 of 6 | 14,208 | 14,208 (stuck 14,006, txdebt 202) |
| `cal_txlost_b` | 6 of 6 | 14,208 | 14,208 (stuck) |
| `cal_skip_ab` | 6 of 6 | 14,208 | 14,208 (stuck) |
| `cal_noinc_b` | 5 of 6 | 11,840 | 11,840 (early and drift) |
| `cal_noinc_a` (after `cal_noinc_ab`) | 1 of 1 that reached it | 2,368 | 2,368 (early and drift) |
| `cal_noinc_ab` | 1 of 6 | 2,368 | 2,368 (early and drift) |
| `cal_dup_ab` | 0 of 6 | | |
| `cal_dup_b` (after `cal_dup_ab`) | not reached | | |

The calibrations that add an arrival did not all finish: `cal_dup_ab` in every build, `cal_noinc_ab` in five and `cal_noinc_b` in one ended in `cudaErrorLaunchFailure`. No question row faulted. The likely reason is T348's: an arrival past zero while the phase still awaits its transaction count faults the launch ([mbarrier.md](../../index/mbarrier.md)), and in these rows every phase after the chosen round has an arrival too many. It was not tested here. In the 13.1 build no row with an extra arrival finished.

**What it shows and what it cannot.** On the B300 the increment is atomic with other threads' arrivals on the same mbarrier, from other warps of the same CTA and from peer CTAs, release and relaxed, `.cta`- and `.cluster`-scoped, whether one lane issues or a whole warp, in clusters of 2 and 4: in over a billion rounds whose arrivals landed among the increments, no update was lost, and none was counted twice (HW0). The detector of a lost increment fired in every trial of every build (`cal_txlost`), and so did that of a lost arrival (`cal_skip`); an arrival too many showed as early and drift in five builds (`cal_noinc`) and otherwise faulted the launch, and the question rows show neither. This is D-C1's basis for this instruction, which T745 and T810 gave only for `expect_tx`, `complete_tx` and native arrivals.

On `sm_90a`, `sm_100a` and `sm_103a` the machine never touches the pending arrival count for this instruction: the +1 PTX names is a +1 on the transaction count, by the same kind of SYNCS reduction as `expect_tx`. `pend_max` agrees: no token of a question row shows more pending arrivals than the barrier's own count.

ptxas merges consecutive pairs on one barrier into one. This keeps PTX's net-zero count, but a program issuing several pairs back to back makes fewer machine updates than it has instructions.

**Caveats.** No row has an arriver in the issuer's own warp. One B300 and one driver; an H200 has not run it. On `sm_80` the increment is an ordinary shared atomic add on the word, `ATOMS.ADD`, beside `ATOMS.ARRIVE`; whether those two are atomic with each other is not measured.

**Files.**
- `outputs/build.txt`;
- `outputs/audit.txt`: `sm_103a`, five builds and the JIT's;
- `outputs/run-<build>.txt`: every row as printed; `outputs/first-try-13.3.txt`: the run that stopped;
- `outputs/audit-sm100a-sm90a.txt`;
- `sass-excerpts.txt` and `sha256.txt`.

Raw outputs (binaries, full SASS, the sm_80 cubins) are in `<hw-outputs>/t1507/` on our B300 node (`SHA256SUMS`).
