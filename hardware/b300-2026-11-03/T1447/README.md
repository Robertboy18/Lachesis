# T1447 (cta2-pair, B300): the CTA pair's paired MMA, store hand-off, multicast commit and dealloc handshake

**Result.** On both builds, each CTA's half of an M = 256 paired MMA with A in Tensor Memory read its own Tensor Memory and wrote its own D, with 0 wrong cells in either rank (`m_geom`). FA4's hand-off of completed `tcgen05.st` writes (default `.release.cta` remote arrives, the leader's default `try_wait`, no after-fence) reached the paired MMA in every round, for the peer's writes and the leader CTA's own, A operand and D operand (`m_fa4`, 0 wrong in about 1.27G cluster-rounds per build). A multicast `tcgen05.commit` observed by each CTA's own `.cta` wait came after the chain's reads of that CTA's shared operands, the issuer's CTA included (`c_fa4`, `c_relaxed`). Each of those zeros is calibrated by the test's rule: every calibration fired in every cell of every round, in both ranks and both builds. These are detector calibrations, not window-matched ones: they open their window by arriving 8,192 cycles before the stores, or by refilling at the commit's issue, so they show the check sees an unordered operand, not a window as narrow as the question's.

The paired dealloc rows had no fault in any row. On 13.3.73 the reuse detector worked: `d_cal` saw every regranted pair overwrite columns still in use. But FA4's handshake (`d_hs`), the cluster barrier (`d_bar`), and the rows that free one rank early (`d_early0`, `d_early1`, `d_mma`) all read 0. So the hazard the handshake guards had no witness in this geometry: a waiting pair needs both its SMs free. The rows built to give it a witness (`d_mmah`, `d_hsh`) did not run as built: no single-CTA holder ran beside a pair CTA (below). On 12.9.86 no Part 2 row had an opportunity at all: its kernel used about 253 registers per thread, so only one CTA fit per SM and no CTA ever waited on another's columns.

Each count below is one row under one ptxas, never pooled.

**Status.** B, `sm_103a`, one run with offline ptxas 13.3.73 and 12.9.86.
- **HW (functional):** the M = 256 Tensor-Memory-operand layout (`m_geom`).
- **HW0 cal. (as compiled):** `m_fa4`, `m_fence` and `m_nowait`, by `m_cal_a` and `m_cal_d`; `c_fa4` and `c_relaxed`, by `c_cal`.
- **HW+:** the calibrations themselves; a CTA's Tensor Memory, used after its own `tcgen05.dealloc.cta_group::2`, read another pair's words (`d_cal`, 13.3.73).
- **HW0, no fault:** the leader's paired MMAs wrote the follower's columns for about 7 µs after the follower freed them (`d_mma`, both builds).
- **Uncalibrated for the handshake (13.3.73), with the detector itself calibrated (`d_cal`):** `d_hs` and `d_bar`.
- **Void:** `d_hsh` and `d_mmah` (geometry not as built).
- **Uncalibrated:** every 12.9.86 Part 2 zero (no opportunities).

**Geometry.** Two-CTA clusters on all 148 SMs; rank 0 leads. The [frozen plan](../../tests/cta2-pair/README.md#the-probe) (as at `d864e4664`; `f9d219e9b` later added one parenthetical) gives every part, and the probe's header gives every value:
- **Part 1 (`m_*`):** FA4's PV step. The probe imitates K:fa4-clc-causal-2cta:1127–1200, 3205–3244 and 6207–6394, in the `help/cta2-cap` capture `6712093b2`. One CTA per SM; 1,024 rounds per launch.
- **Part 3 (`c_*`):** a chain of 32 paired MMAs reading both CTAs' shared operands; a multicast commit to EMPTY in both CTAs; each CTA's loader waits and bulk-refills 16 KiB. One CTA per SM; 1,024 trials per launch.
- **Part 2 (`d_*`):** two CTAs per SM by shared memory, each pair taking all 512 columns. In holder mode (`d_hsh`, `d_mmah`), one pair CTA per SM, with a second kernel of single-CTA 512-column holders.

Every row ran 30 s.

**Counts, Parts 1 and 3.**
- `n` counts the cluster-rounds (Part 1) or cluster-trials (Part 3), the opportunities. It is the same for both ranks and equals launches × 74 × 1,024.
- `cells` counts per rank, and equals `n` × 16,384.
- `wrong` is given as rank 0 / rank 1.
- The raw lines are each rank's `total` line in the [cleaned log](cta2.out).
- go.sh's summary block ([843](cta2.out#L843)–[879](cta2.out#L879)) prints only the first `total` line of each row, which is rank 0's for Parts 1 and 3. Rank 1's totals are the second line of each pair below, and equal rank 0's in every row.

| ptxas | row | n | cells per rank | wrong (r0 / r1) | raw lines |
| --- | --- | ---: | ---: | ---: | --- |
| 13.3.73 | `m_geom` | 1,159,903,232 | 19,003,854,553,088 | 0 / 0 | [302](cta2.out#L302), [303](cta2.out#L303) |
| 13.3.73 | `m_fa4` | 1,264,777,216 | 20,722,109,906,944 | 0 / 0 | [317](cta2.out#L317), [318](cta2.out#L318) |
| 13.3.73 | `m_fence` | 1,265,686,528 | 20,737,008,074,752 | 0 / 0 | [330](cta2.out#L330), [331](cta2.out#L331) |
| 13.3.73 | `m_cal_a` | 433,741,824 | 7,106,426,044,416 | all / all | [345](cta2.out#L345), [346](cta2.out#L346) |
| 13.3.73 | `m_cal_d` | 289,312,768 | 4,740,100,390,912 | all / all | [362](cta2.out#L362), [363](cta2.out#L363) |
| 13.3.73 | `m_nowait` | 1,268,641,792 | 20,785,427,120,128 | 0 / 0 | [377](cta2.out#L377), [378](cta2.out#L378) |
| 13.3.73 | `c_geom` | 962,127,872 | 15,763,503,054,848 | 0 / 0 | [390](cta2.out#L390), [391](cta2.out#L391) |
| 13.3.73 | `c_fa4` | 938,864,640 | 15,382,358,261,760 | 0 / 0 | [403](cta2.out#L403), [404](cta2.out#L404) |
| 13.3.73 | `c_relaxed` | 921,511,936 | 15,098,051,559,424 | 0 / 0 | [416](cta2.out#L416), [417](cta2.out#L417) |
| 13.3.73 | `c_cal` | 514,973,696 | 8,437,329,035,264 | all / all | [429](cta2.out#L429), [430](cta2.out#L430) |
| 12.9.86 | `m_geom` | 1,161,039,872 | 19,022,477,262,848 | 0 / 0 | [578](cta2.out#L578), [579](cta2.out#L579) |
| 12.9.86 | `m_fa4` | 1,276,901,376 | 20,920,752,144,384 | 0 / 0 | [591](cta2.out#L591), [592](cta2.out#L592) |
| 12.9.86 | `m_fence` | 1,263,337,472 | 20,698,521,141,248 | 0 / 0 | [604](cta2.out#L604), [605](cta2.out#L605) |
| 12.9.86 | `m_cal_a` | 431,165,440 | 7,064,214,568,960 | all / all | [617](cta2.out#L617), [618](cta2.out#L618) |
| 12.9.86 | `m_cal_d` | 288,479,232 | 4,726,443,737,088 | all / all | [634](cta2.out#L634), [635](cta2.out#L635) |
| 12.9.86 | `m_nowait` | 1,277,962,240 | 20,938,133,340,160 | 0 / 0 | [649](cta2.out#L649), [650](cta2.out#L650) |
| 12.9.86 | `c_geom` | 747,302,912 | 12,243,810,910,208 | 0 / 0 | [662](cta2.out#L662), [663](cta2.out#L663) |
| 12.9.86 | `c_fa4` | 747,454,464 | 12,246,293,938,176 | 0 / 0 | [675](cta2.out#L675), [676](cta2.out#L676) |
| 12.9.86 | `c_relaxed` | 748,136,448 | 12,257,467,564,032 | 0 / 0 | [688](cta2.out#L688), [689](cta2.out#L689) |
| 12.9.86 | `c_cal` | 476,176,384 | 7,801,673,875,456 | all / all | [701](cta2.out#L701), [702](cta2.out#L702) |

In the table, "all" means `wrong` equals `cells`. Every wrong cell in the calibrations was in the A part, never the Y part (`wrong_y=0`).

The logged classes, the same on both builds and both ranks:
- `m_cal_a`: `a_stale` with stale-chunk mask 0xff (all 8 chunks held the previous round's P), and no `a_peer`. The stale values decode to the cell's own CTA as source.
- `m_cal_d`: `a_zero`. The cell held exactly Y_t: the correction warps' D store landed after the MMA wrote D.
- `c_cal`: values 1,104–1,200, strictly between the two trials' products (512 and 2,048), so the refill landed inside the chain, not before it.

**Counts, Part 2.**
- `pairs` counts pair teardowns.
- `foreign` is the number of words a pair CTA read that were not its own, as rank 0 / rank 1.
- `overlaps` counts a later holder writing before an earlier one's last read on that SM.
- `queued` counts later holders whose allocation was issued before that read, i.e. the overlap measure's opportunities.
- The holder column gives `holder_foreign` / `holder_timeouts` / `sm_mismatch`; `sm_mismatch` counts SMs per launch not showing one pair CTA and one holder.
- Every row has `undone=0`, `same_sm=0` and `row_exit=0`.

| ptxas | row | pairs | foreign (r0 / r1) | overlaps | queued | holders | raw lines |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| 13.3.73 | `d_bar` | 7,423,680 | 0 / 0 | 0 | 7,423,680 | — | [456](cta2.out#L456) |
| 13.3.73 | `d_hs` | 7,329,552 | 0 / 0 | 0 | 7,329,552 | — | [470](cta2.out#L470) |
| 13.3.73 | `d_early0` | 7,452,540 | 0 / 0 | 0 | 7,452,540 | — | [484](cta2.out#L484) |
| 13.3.73 | `d_early1` | 6,642,240 | 0 / 0 | 0 | 6,642,240 | — | [498](cta2.out#L498) |
| 13.3.73 | `d_mma` | 6,349,348 | 0 / 0 | 0 | 6,349,348 | — | [512](cta2.out#L512) |
| 13.3.73 | `d_hsh` | 3,090,240 | 0 / 0 | 0 | 2,963,055 | 0 / 0 / 5,926,110 | [529](cta2.out#L529), [530](cta2.out#L530) |
| 13.3.73 | `d_mmah` | 3,074,626 | 0 / 0 | 0 | 2,964,684 | 0 / 0 / 5,929,368 | [547](cta2.out#L547), [548](cta2.out#L548) |
| 13.3.73 | `d_cal` | 11,462,452 | 21,936,185,937,920 / 21,912,975,772,672 | 11,462,452 | 0 | — | [562](cta2.out#L562) |
| 12.9.86 | `d_bar` | 8,212,520 | 0 / 0 | 0 | 0 | — | [729](cta2.out#L729) |
| 12.9.86 | `d_hs` | 8,167,232 | 0 / 0 | 0 | 0 | — | [743](cta2.out#L743) |
| 12.9.86 | `d_early0` | 8,213,556 | 0 / 0 | 0 | 0 | — | [757](cta2.out#L757) |
| 12.9.86 | `d_early1` | 8,201,124 | 0 / 0 | 0 | 0 | — | [771](cta2.out#L771) |
| 12.9.86 | `d_mma` | 8,204,972 | 0 / 0 | 0 | 0 | — | [785](cta2.out#L785) |
| 12.9.86 | `d_hsh` | 3,074,330 | 0 / 0 | 0 | 2,903,517 | 0 / 0 / 5,807,034 | [802](cta2.out#L802), [803](cta2.out#L803) |
| 12.9.86 | `d_mmah` | 3,085,874 | 0 / 0 | 0 | 2,918,318 | 0 / 0 / 5,836,636 | [820](cta2.out#L820), [821](cta2.out#L821) |
| 12.9.86 | `d_cal` | 8,183,068 | 0 / 0 | 0 | 0 | — | [835](cta2.out#L835) |

On 13.3.73, `queued` in `d_bar` through `d_mma` equals `pairs`. That is one per SM per launch: the second CTA on every SM waited for the first's columns, about 178–243 µs (`queued_wait_ns`). `d_cal`'s overlaps lasted about 215–250 µs (p0–p100 of `overlap_ns`).

**Acceptance.**
- All 36 preflight audits are PASS ([292](cta2.out#L292)) under `audit.py` at `d864e4664`.
- Both builds print `m_fa4/m_fence opcodes: same but for NOPs … and order` ([145](cta2.out#L145), [290](cta2.out#L290)).
- Every row exits 0, and the run ends `DONE rc=0` ([880](cta2.out#L880)).
- Every count reconciles with launches times clusters (or CTAs) times rounds.

The test's calibration rule is `(1 − p)^n < 0.01`, with `p` the same build's calibration fraction in the same rank and `n` the question's opportunities.
- **Parts 1 and 3:** every calibration has `p = 1` in both ranks and both builds, so the expression is 0 for every question row there.
- **Part 2:** the test's rule defines opportunities only for Parts 1 and 3. Here `p` is taken per opportunity: a later CTA on an SM whose allocation was issued before the earlier CTA's last access. On 13.3.73 the detector calibration `d_cal` overlapped at every one of them (11,462,452 overlaps, one per SM per launch), so `p = 1`. Taken as wrong words over checked words instead, `p` is about 0.23 per rank; either way (1 − p)^n is about 0 for `d_hs`'s and `d_bar`'s 7.3–7.4M opportunities. On 12.9.86 `d_cal` never had an opportunity (`queued = 0`, overlaps 0), so `p` is undefined there.

**What Part 1 separates.**
- **`m_geom` (0 wrong, PTX-ordered on every edge):** fixes the layout. Each CTA's half of an M = 256 `kind::f16` paired MMA with A at `[ta + 8c]` took its 128 A rows from its own Tensor Memory, by lane, and wrote its own 128 D rows. Values encoded per rank and lane would have shown any other source as `a_peer` or `a_other_lane`; the calibrations decode as own-source stale chunks too.
- **`m_fa4`:** FA4's form, audited. The writers' arrive is a bare `SYNCS.ARRIVE.TRANS64.RED.A1T0` waiting on scoreboard SB4, which `wait::st`'s `FENCE.VIEW.ASYNC.T` sets, with no `MEMBAR`. The leader's `UTCHMMA.2CTA` follows its `TRYWAIT` loop exit with no `CCTL.IVALL` or `MEMBAR` on some path ([13.3.73 audit](13.3.73/cta2-pair-m_fa4.audit), [12.9.86 audit](12.9.86/cta2-pair-m_fa4.audit)).
  - Its zeros in both ranks are calibrated by `m_cal_a` (A) and `m_cal_d` (D): the completed stores' hand-off is the machine's order for the peer's writes (rank 1) and the leader CTA's own (rank 0).
  - The calibrations open their window with an arrive 8,192 cycles ahead of the stores, so they show that the check sees an unordered operand. They do not show a window the size of the question's.
- **`m_nowait` reading 0 (calibrated):** the stores land before a cross-SM arrive's round trip can start the MMA even without `wait::st`. So `m_fa4`'s zero does not isolate `wait::st`.
- **`m_fence`:** differs from `m_fa4` only by one empty `NOP` per MMA run (wait mask 0, per the test's SASS-check section). So its zero repeats `m_fa4`'s, and the after-fence's effect is not testable as compiled.

**What Part 3 separates.** `c_cal`'s refill, issued at the commit's issue, landed mid-chain in every trial in both ranks. So `c_fa4`'s zeros are calibrated in both ranks: the multicast commit's arrival, observed by each CTA's own default `.acquire.cta` wait, came after the chain's reads of that CTA's shared A and B. That holds for rank 1, as T676 measured, and now for rank 0, the issuer's own CTA. `c_relaxed` is the same machine code as `c_fa4` under both builds (identical SASS, encodings included), so it repeats `c_fa4`'s zero and does not separate `.relaxed.cta` from `.acquire.cta`. The refill is a non-tensor `cp.async.bulk.shared::cta.global`, not FA4's tensor-map `.cta_group::2` fill completing on the even CTA's barrier.

**What Part 2 separates, and the calibrations that did not fire.**
- **13.3.73, `d_bar` and `d_hs`:** no fault, and no foreign word or overlap, in 7.3–7.4M pair teardowns. Each had one queued successor per SM, and the detector (`d_cal`) fired at every such opportunity. So with FA4's handshake, and with the cluster barrier, no pair's columns were regranted while it used them.
- **`d_early0` and `d_early1` (one rank frees after one round while its peer runs 64):** also read 0, as predicted (outcome iv), with every queued successor waiting about 180–240 µs, until the late rank freed. An early paired dealloc did not let a waiting pair take the late rank's columns in use. That excludes outcome (ii), a dealloc freeing the peer's columns for regrant at once, for pair contenders. But a waiting pair needs both its SMs free, so it cannot separate a local free from a free deferred to the peer's dealloc.
- **`d_mma`:** the follower frees, and the leader's 64 paired MMAs then write both CTAs' columns 0–127 for about 7 µs. It read 0 the same way. In every pair the follower's warp passed its dealloc 6.7–14.8 µs before the leader issued its own (`early_ret_after_late_issue=0`), so the dealloc did not hold the warp for its peer. No MMA into the freed columns faulted.
- **So the handshake guarded nothing the machine showed in this geometry.** `d_hs`'s zero is calibrated as "no reuse under use", but not against a failure of the handshake, as the plan's outcome (iv) predicted.
- **`d_mmah`, built to give that failure a witness, did not fire, and neither row ran as built.** It used single-CTA holders, which need only the follower's SM. But `sm_mismatch` averages 139.8–142.7 of 148 SMs per launch in `d_hsh` and `d_mmah` on the two builds, against the 0 the plan required. In all four rows it is exactly twice `queued`: 5,926,110 = 2 × 2,963,055; 5,929,368 = 2 × 2,964,684; 5,807,034 = 2 × 2,903,517; 5,836,636 = 2 × 2,918,318.

  With one pair CTA per SM, that relation means:
  - about 70–71 `%smid` values per launch show two holders, one queued behind the other, and as many show none;
  - on the other SMs, about 6 per launch, the one holder was not queued behind its pair either, so its allocation was issued after the pair's last access;
  - no holder ever queued behind a pair CTA.

  Two holders and a pair CTA need 2 × 82,944 + 123,904 = 289,792 bytes of shared memory, more than the SM's 233,472, so wherever two holders ran no pair CTA was resident. So no holder ran beside a pair CTA, while resources allowed one beside each, by shared memory and, on both builds, by registers. The reading assumes `%smid` is unique per physical SM within each kernel. A mere renumbering between the cluster kernel and the plain kernel would still show one pair and one holder per id, so it cannot explain ids with two holders.

  `holder_timeouts` is 0 whether holders ran beside or after the pairs: it shows only that no holder blocked the pairs. The harness launched the two kernels on two streams with no dependency between them, so why they did not overlap is not established.

  So `d_mmah`'s zero is no evidence about a freed half's regrant, and `d_hsh` (the question it was to calibrate) is void.
- **12.9.86: every pair-only Part 2 row has `queued = 0`, and `d_cal` is all 0.** Under 12.9 the Part 2 probe uses registers up to R252, so at least 253 per thread (256 as allocated, in units of 8). Two 160-thread CTAs then need about 81,920 of the SM's 65,536 registers, so only one CTA was resident per SM and the second wave started after the first had exited. The harness checks residency by shared memory only. So 12.9.86's Part 2 zeros had no opportunity and are uncalibrated. Its `no fault` results stand; its `early_ret_after_late_issue` in `d_mma` (0, by 6.7 µs or more) agrees with 13.3.73's. In holder mode one pair CTA per SM fits on 12.9 too (the holder uses up to R53), but those rows failed as on 13.3.73.
- **The `d_early*` dealloc times are an artifact (T987).** In those rows the dealloc's issue time is the `CS2R SR_GLOBALTIMERLO` right after `BAR.SYNC.DEFER_BLOCKING 0x2`, which reads before the barrier completes ([13.3.73](13.3.73/cta2-pair-d_early0.sass#L299), [12.9.86](12.9.86/cta2-pair-d_early0.sass#L347)). The numbers show it. The early rank's `dealloc_ns` is 2.3–5.4 µs, about one users' round. The late rank's is about 150–240 µs, about its 64 rounds. `early_ret_before_late_issue_ns` is negative throughout (−2.2 to −5.3 µs in `d_early0`). So both ranks' timers bracket their users' rounds, not the dealloc, and both ranks' `dealloc_ns`, as well as those rows' `early_ret_after_late_issue`, are void.

**For the two-CTA design (#23).**
- **The M = 256 paired MMA with A in Tensor Memory:** supported. Each CTA's half reads its own Tensor Memory rows and writes its own D, on both builds. This is a functional fact from one geometry (`kind::f16`, N = 128, FA4's instruction descriptor, bf16).
- **FA4's store hand-off without the after-fence:** supported as compiled. Completed `tcgen05.st` writes, relayed by a default `.release.cta` remote arrive and the leader's default wait, reached the paired MMA in both CTAs, for both A and D. That is HW0 cal. on one machine, two builds.
  - The after-fence compiles to an empty `NOP`, so the record cannot say whether PTX's after-fence matters.
  - `wait::st` was not separated: `m_nowait` also read 0.
  - No delay-matched row ran.
  - The calibration's window is much wider than the question's.
- **The multicast commit, each CTA's `.cta` wait, and the refill:** supported for both CTAs, the issuer's included (HW0 cal.).
  - The default and `.relaxed.cta` waits are one program here, so they are not separated.
  - FA4's tensor-map `.cta_group::2` refill remains unmeasured.
- **The paired dealloc handshake:**
  - **Supported:** no fault in any row, and no reuse under use with it, in a calibrated detector, on 13.3.73.
  - **Open:** whether it is needed on this machine. Without it, no pair contender could reach the columns. The single-CTA witness did not run as built: no holder ran beside a pair. On 12.9.86 Part 2 measured nothing.
  - **The next run needs:**
    - Part 2's registers capped for two CTAs per SM, with a register check in the harness;
    - holders shown to run beside the pairs, for example by a check that a pair is still running when the holder is granted;
    - the issue timer read after an instruction that depends on the barrier.
  - Until then the handshake's need rests on PTX's text (S:41456–41460).

**Procedure.**
- **When and where:** November 25, 2026, about 01:30–01:58 ET, on one NVIDIA B300 SXM6 AC (148 SMs, driver API version 13040), at `sm_103a`.
- **Toolchains:** offline ptxas `cuda_13.3.r13.3/compiler.38244171_0` (13.3.73) and `cuda_12.9.r12.9/compiler.36037853_0` (12.9.86), both disassembled with cuobjdump 13.3.73 ([toolchain banners](13.3.73/toolchain.txt), [12.9.86](12.9.86/toolchain.txt)).
- **Runner:** the [runner](../../tests/cta2-pair/go.sh) at `d864e4664` preflights all 18 rows per assembler, auditing `cuobjdump -sass` of the cubin passed to the harness, then runs each row for 30 s.
- **Not covered:** no JIT, other GPU, `tcgen05.cp`, M = 128 paired MMA, odd-rank issuer, or tensor-map refill.

**Files.**
- **Test source:** the [test source](../../tests/cta2-pair/) at `d864e4664`. Its `probe.ptx.in`, `harness.cpp`, `audit.py` and `go.sh` are byte-for-byte those in this checkout; only its README has changed since. The shared `run.inc` and `driver.hpp` in the checkout match that revision.
- **Log:** the [cleaned aggregate log](cta2.out) replaces only the assembler installation paths with version labels, preserving raw line numbers.
- **Row files:** the [13.3.73](13.3.73/) and [12.9.86](12.9.86/) directories hold each row's original PTX, cubin, SASS, output and audit, plus the toolchain banner.
- **Manifest:** the [SHA-256 manifest](sha256.txt) covers the sources, dependencies, cleaned log and all run artifacts. Verify with `shasum -a 256 -c sha256.txt` from this directory.
