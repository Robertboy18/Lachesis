# T1546 (B300) — the six paired-MMA litmus outcomes stand at the well-formed M = 256 descriptor, not the ill-formed `0x04020010` the reduced litmus files spell

**Question.** Six `litmus/` tests of the paired MMA (`tcgen05.mma.cta_group::2`) spell the instruction descriptor `0x04020010` (M = 64, N = 8). That shape is outside what PTX gives `.cta_group::2` dense `.kind::f16` (Table 48, S:38734–38748: M = 128 or 256, N a multiple of 16 up to 256), so the MMAs are ill-formed as written; each file carries the note "not FA4's M = 256 descriptor … the paired layout must be revisited when D131 is lifted" and is decided today only by the refusal of `.cta_group::2` (D131). The descriptor is a modeling placeholder (it is the single-CTA composed example's, `mma-composed-release-arrive-ld.litmus`), **not** the descriptor the records behind these tests ran. When D131 is lifted the files need a well-formed descriptor. Do their outcomes stand at the well-formed M = 256 descriptor each record used, on today's B300?

The six:

| litmus (`litmus/…`) | record | expectation | the outcome |
| --- | --- | --- | --- |
| `tcgen05/paired-fa4-epilogue-arrive-before-ld-spin-next-mma-overwrites` | T1467 (cal_E, spin 8192) | `allowed` | the leader's next paired MMA overwrites O before the follower's epilogue load (32.0 for 16.0) |
| `tcgen05/paired-fa4-rescale-arrive-before-ld-st-next-mma-stale` | T1467 (cal_R, spin 0, shape R) | `allowed` | the follower's O reads the unscaled accumulate (32.0 for 48.0) |
| `tcgen05/paired-fa4-epilogue-unwaited-ld-default-remote-arrive-next-mma` | T1467 (as compiled) | `unseen` | never observed; the compiled epilogue's loads return before the arrive |
| `tcgen05/paired-fa4-rescale-unwaited-ld-st-default-remote-arrive-next-mma` | T1467 (as compiled, shape R) | `unseen` | never observed; the arrive follows `wait::st`'s fence |
| `async/paired-commit-alone-not-leader-store` | T590 | `allowed` | the unfenced multicast commit leaves the leader's earlier global store stale at the epilogues |
| `async/service-paired-multicast-commit-unawaited-all-destinations` | T1021 (mask 0x5), T867 | `allowed` | every destination the mask selects is serviced while the issuer never waits |

**Finding.** Every record behind these six already ran at a well-formed M = 256 descriptor; `0x04020010` never reached the hardware.

- **T1467** ran FlashAttention-4's own 2-CTA forward, whose paired MMAs carry FA4's descriptor **`0x10210490`** (M = 256 N = 128 `kind::f16`), and `cta2-pair` (T1447/T1448) is the reduced copy of the same hand-offs at that descriptor.
- **T590** (`b4/T590/test.cu:55`, on our B300 node) and **T1021** (`b4/T1021/test.cu:91`, `test-b.cu:45`) both issue `tcgen05.mma.cta_group::2.kind::f16` with c70's descriptor **`0x10200010`** (M = 256 N = 128, f16 A/B, f32 D). For these two the MMA's operands are left unwritten and its result is never read, so the outcome — whether the commit publishes, whether service reaches a destination — is independent of the MMA's shape.

This record re-runs the reduced hand-off families and the commit/service harnesses on today's B300 (2026-12-11, ptxas 13.3.73), confirming each outcome occurs at the well-formed M = 256 descriptor. The SASS of every cubin run carries `UTCHMMA.2CTA` with the stated descriptor ([sass-excerpts.txt](sass-excerpts.txt)); none carries `0x04020010`.

## Results

**cta2-pair, `m_*` rows** (one CTA per SM, 288 threads, M = 256 N = 128 paired `kind::f16` MMAs with descriptor `0x10210490`; the reduced FA4 hand-off, [hardware/tests/cta2-pair](../../tests/cta2-pair/README.md); ptxas 13.3.73, 8 s/row, one toolchain; device B300 SXM6 AC, sm_count 148, driver 13050). Full driver log and per-row `.out` in [outputs/](outputs/).

| row | what it is | result (both ranks) | what it backs |
| --- | --- | --- | --- |
| `m_geom` | every edge ordered (release/acquire + after-fence) | `wrong=0` (4,106 launches) | layout control: each CTA's half reads its own TMEM |
| `m_fa4` | FA4's form: default arrives, default `try_wait`, no fences | **`wrong=0`** (3,039 launches) | the as-compiled hand-off **holds** at M = 256 (the two `unseen` litmus) |
| `m_cal_a` | S warps arrive before their A stores, then spin 8,192 | rank 0 `wrong_a=1,473,466,101,760` of 1,473,677,099,008 cells (rank 1 `wrong_a=1,473,461,014,528`) | the A-operand window **fires**, calibrating the zeros |
| `m_cal_d` | C warps arrive before their D stores, then spin | **`wrong>0`**: rank 0 `wrong_y=1,715,968`, `wrong_a=992,024,534,528`; rank 1 `wrong_y=1,961,280`, `wrong_a=999,297,393,856` | the D-operand overwrite/stale **fires** at M = 256 (the two `allowed` cal_E/cal_R litmus) |
| `m_nowait` | arrive after the stores but before `wait::st` | `wrong=0` (3,311 launches) | informative; `wait::st` keeps the stores ahead in this geometry |

`m_cal_d`'s `wrong_y` (the MMA read a stale round's D: `y_stale`) and `wrong_a` (the D store landed after the MMA: `a_zero`) are exactly the overwrite/stale the cal_E and cal_R litmus assert, now shown at the well-formed M = 256 descriptor; `m_fa4`'s zero, calibrated by `m_cal_a`/`m_cal_d` firing in the same run, is the as-compiled hold the two `unseen` litmus assert.

**T590, commit-alone** (`b4/T590/test.cu`, idesc `0x10200010`, M = 256 N = 128; 74 two-CTA clusters, 4 launches × 2 reps; [outputs/commit-service.txt](outputs/commit-service.txt)):

| mode | sequence | mismatched / checked |
| --- | --- | --- |
| 3 | calibration: payload stored 8,192 cyc **after** the commit | 77,594,624 / 1,319,108,608 (every rep) |
| 0 | unfenced nonempty paired commit | **288** / 1,319,108,608 (rep 1); 0 (rep 2) |
| 1 | `fence.release.cluster` before the commit | 0 / 1,319,108,608 |
| 2 | `fence.release.cta` before the commit | 0 / 1,319,108,608 |

The unfenced commit left the leader's earlier global store stale (288 words, rep 1), as in T590 (stale in 10 of 40 runs: a narrow window — 0 in rep 2 here); the calibration fires; `fence.release.cluster` publishes. The `allowed` outcome occurs at M = 256.

**T1021, service** (idesc `0x10200010`, M = 256 N = 128; 4 launches). `test.cu`, two-CTA mask 0x3 (reproduces T867): QUESTION (issuer never waits) completed **75,776 / 75,776** in each rank, the count-two calibration stalling (completed 0, stalls 74). `test-b.cu`, four-CTA masks:

| mask | selected ranks | QUESTION completed (each selected rank) | calibration |
| --- | --- | --- | --- |
| 0x3 | 0, 1 | 37,888 / 37,888 | stalls |
| **0x5** | **0, 2** | **37,888 / 37,888** | stalls |
| 0xa | 1, 3 | 37,888 / 37,888 (issuer rank 0 unselected: 0) | stalls |
| 0x4 | 2 | 37,888 / 37,888 (issuer rank 0 unselected: 0) | stalls |
| 0x2 | 1 | 37,888 / 37,888 (issuer rank 0 unselected: 0) | stalls |

Every destination the mask selects is serviced while the issuer never waits; an unselected issuer is not signalled. The `service-paired-multicast` litmus's mask-0x5 outcome occurs at M = 256.

## What it backs, per litmus (expectations unchanged)

- The two **cal_E / cal_R** litmus (`allowed`, overwrite/stale): `m_cal_d` fires at M = 256 `0x10210490`, and T1467 ran cal_E/cal_R on FA4 itself at M = 256 every launch (cal_E behind a spin ≥ 2,048; cal_R where the rescale runs). The descriptor may be updated `0x04020010` → `0x10210490` with the matching operand layout; `allowed` stands.
- The two **as-compiled** litmus (`unseen`, holds): `m_fa4` holds at M = 256, and T1467 ran these exact forms (the epilogue's `tcgen05.ld` with no `wait::ld`, the rescale's `wait::st`-then-arrive) on FA4 at M = 256, 0 wrong of 296,572+ production launches, calibrated. Note `cta2-pair` does **not** realize the `wait::ld`-free epilogue load ([cta2-pair "Not covered"](../../tests/cta2-pair/README.md)); that form's M = 256 backing is T1467 alone, which `m_fa4` corroborates for the waited hand-off. Descriptor → `0x10210490`; `unseen` stands.
- **paired-commit-alone** (`allowed`): T590's commit-alone stale occurs at M = 256 `0x10200010` (288 words; calibration fires; release.cluster clean). Descriptor → `0x10200010`; `allowed` stands.
- **service-paired-multicast** (`allowed`): T1021's mask-0x5 service reaches both selected destinations at M = 256 `0x10200010` (37,888 / 37,888). Descriptor → `0x10200010`; `allowed` stands.

The litmus-file edits (descriptor and operand layout) are a model-side change; they are proposed, not made here. This record edits only `hardware/`.

## Method

- **cta2-pair**: `ROWS="m_geom m_fa4 m_nowait m_cal_a m_cal_d" PTXAS_LIST=<13.3> SECONDS_PER_ROW=8 OUT=… hardware/tests/cta2-pair/go.sh`. The preflight (every row assembled, SASS audited) PASSed for all five rows before any GPU work (see the head of [outputs/cta2-pair-run.log](outputs/cta2-pair-run.log)). One toolchain and a short `SECONDS_PER_ROW` suffice here: the full statistics are T1447/T1448's; this is a dated re-confirmation at M = 256.
- **T590 / T1021**: the records' own harnesses on our B300 node (`b4/T590/test.cu`; `b4/T1021/test.cu` and `test-b.cu`), copied to scratch and rebuilt with CUDA 13.3 (`nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -lcuda`), run with their default arguments. Both already spell `0x10200010`; nothing in the sources was changed.
- **SASS**: `cuobjdump -sass -arch sm_103a` of each cubin; the paired MMA (`UTCHMMA.2CTA`) and its descriptor confirmed ([sass-excerpts.txt](sass-excerpts.txt)). Cubins and full dumps kept on the node, hashed in [sha256.txt](sha256.txt).

## Run

2026-12-11, our B300 node (B300 SXM6 AC), through the agent board as backfill on one GPU, two launches (`cta2-pair` m_* rows; then T590, T1021, T1021b in turn), each under a host time limit, output captured to files. Outputs in [outputs/](outputs/); [sha256.txt](sha256.txt) hashes the committed outputs and the node-kept cubins, binaries and SASS.

**Caveats.**
- One machine, one ptxas (13.3.73) for the fresh confirmation: each occurrence is HW+ on the B300 under that ptxas; the originals (T1467, T590, T1021) carry the full statistics and both toolchains. The GPU was shared with other backfill; trial counts are time- or launch-bounded as the harnesses set them.
- T590's commit-alone window is narrow (288 of 1.3G in rep 1, 0 in rep 2), as in T590 itself (10 of 40 runs). The outcome is `allowed` (the machine showed it); this run is one more occurrence, not a rate.
- The `wait::ld`-free epilogue-load form of the two `unseen` litmus is not realized by `cta2-pair` and was not re-run here; its M = 256 evidence remains T1467.

Status: HW+ (the four `allowed` outcomes reproduced at M = 256), HW0 cal. (the two `unseen` holds, calibrated by the firing rows in the same runs) · B only · ptxas 13.3.73 · confirms T1467, T590, T1021 at M = 256 for the six reduced litmus tests.
