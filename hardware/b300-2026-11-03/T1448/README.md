# T1448 (cta2-price, B300): the two-CTA pick's open edits priced, and T1447's Part 2 rerun

**Result.** In reduced copies of each kernel's own protocol (the test's README says what is kept and what is left out), the pick's G1 relay costs far more than 1% beyond E-reacquire at every shape and under both ptxas: ×1.083–1.098 at `fa4-clc-causal-2cta`'s shape (seqlen 4,096 and 8,192) and ×1.340–1.345 at TxVerify's FP16 GEMM's. Neither other placement tried is cheaper: after the fill's copies ×1.213–1.221 and ×1.574–1.577, on the MMA thread ×1.224–1.251 and ×1.660–1.665. A 1,500-cycle spin at the relay's place costs more than G1 everywhere (×1.592–1.696 and ×1.645–1.650; at the GEMM's shape the MMA-thread relay costs more than even the spin), so the relay costs the producer less than such a spin there, but enough to make it the pipeline's bottleneck. Everything else the test prices is free, except the hand-back at seqlen 4,096: E-reacquire ×0.999–1.002; the `.acquire.cluster` response waits ×0.999–1.000; E-mapa with E-b128 ×1.001–1.002 over those waits, with the same values; the CLC hand-back ×1.005–1.006 at seqlen 8,192, ×1.000–1.002 in the GEMM and ×1.010–1.012 at seqlen 4,096, where 12.9.86's interval lies above 1% and 13.3.73's straddles it. The noise floor (the A/A arm's mean) is within ±0.07% of 1 in every cell; the 1% calibration reads ×1.009–1.012 in every cell, so the timer sees 1%. Every cell is `inc.` for clock-event reason `0x4` (software power cap) in most GPU samples, as T1445's large cells were.

T1447's Part 2 rerun: with registers capped, 12.9.86's pair-only rows now had opportunities (every pair queued), and no row faulted, regranted columns under use or read a foreign word except the detector's control `d_cal`, which fired on both builds. Freeing one rank early again showed nothing: the hazard FA4's dealloc handshake guards still has no witness. The holder rows built to give it one are void again: no holder ran beside a pair CTA (`holder_beside=0`, and every pair's 0.5 s hold for the holders timed out). Registers and shared memory both fit by footprint, so registers alone did not cause T1447's failure (its 13.3.73 holder rows already fit by registers); the cause is still not established.

**What it supports for the pick's edits, and D174.**
- **The D174 question arises, on the GEMM's price.** It asks for a looser rule if the odd ring's relay edit costs over 1%. The relay costs over 1% in every reduced copy, at both kernels' shapes and under both ptxas, and the alternative placements tried are worse. The test's own rule sends a price above 1% to a whole-kernel run before D174 is asked for, and that rule is met for neither kernel: it cannot be met for the GEMM, and it is pending for fa4.
  - **For the GEMM** no such run is possible here: TxVerify's kernels may not be built or run. The reduced copy keeps the GEMM's mainloop (its ring, both MMA warps and the accumulator hand-back) and drops only the epilogue's staging, so ×1.34 is the closest estimate of the GEMM's own price there is. It is not a measurement of the kernel, and whether the kernel's epilogue or scheduling hides part of it is not shown. On that estimate the question arises now.
  - **For `fa4-clc-causal-2cta`** the copy leaves out the softmax that paces the kernel's MMA warp. By the test's bound argument (argued, not measured), the kernel's price is at most about ×1.10. By the test's rule it goes to a run of the kernel itself before D174 is asked on its account, and that run needs a captured launch.
- **Free by this record:** E-reacquire in these reduced copies (T1445's ×1.05 at the whole one-CTA kernel's large shape came with register and uniform-datapath changes a reduced copy cannot show); the `.acquire.cluster` waits on the CLC responses (T743's price, replicated); E-mapa and E-b128 (HW-H9).
- **The CLC hand-back (HW-H5)** is about 1% at seqlen 4,096 (above 1% under 12.9.86, straddling it under 13.3.73), against the judge's prediction of ≤ 1% at seqlen ≥ 4,096, and below 0.6% elsewhere. The reduced copy does not bound the kernel's price here: the fence's cost depends on what the arriving warps have in flight, which the copy changes. By the test's README, a reading near 1% calls for the whole kernel too.

**Status.**
- **Prices:** B, `sm_103a`, one run under offline ptxas 13.3.73 and 12.9.86. The paired rotation and its A/A control hold, but every price cell is `inc.` for clock-event reason `0x4`.
- **HW (functional):** the response and coverage checks of every arm, before and after timing, in every bench; E-mapa's two forms give one address.
- **`ptxas` (static lowering):** the SASS facts below.
- **Part 2:**
  - **HW0, no fault:** `d_bar`, `d_hs`, `d_early0`, `d_early1` and `d_mma` on both builds.
  - **HW+:** `d_cal`, on both builds. It is the detector's control.
  - **Uncalibrated for the handshake's hazard:** `d_hs` and `d_bar`. The detector itself is calibrated by `d_cal`.
  - **Void:** `d_hsh` and `d_mmah`, because the geometry was not as built.

**Run.** November 25, 2026, 04:45–05:00 ET, one B300 (148 SMs, driver 13040). The test source is `hardware/tests/cta2-price/` at `be227d9fc`, with `hardware/tests/cta2-pair/` patched there for Part 2. The command was its `go.sh` with defaults: two toolchains, three benches each, 512 rounds per bench, then eight Part 2 rows each of 30 s. The run's preflight passed all 54 builds and rows, and the run exited 0 ([log](price.out)).

The archive:
- per toolchain, every build's PTX, cubin, SASS and audit;
- per bench, `summary.md`, `timing.csv`, `checks.txt`, `bench.out` and `gpu.csv`;
- the Part 2 rows' files under `cta2-pair/`;
- the manifest [sha256.txt](sha256.txt).

Every archived PTX equals the source's preprocessed text at `be227d9fc`, whitespace apart (38 of 38). No other compute process was on the GPU during any bench (`apps.txt` is empty).

**Geometry.** The [test's README](../../tests/cta2-price/README.md) (at `be227d9fc`) gives the arms, the benches and the timing.
- **fa4's shape:** 512 threads, 232,448 bytes of dynamic shared memory, six 16 KiB KV stages and two 32 KiB Q stages per CTA, 32 paired M = 256 MMAs per KV block, and 1,024 hand-back arrivals per response. The benches are `f4k` (seqlen 4,096, 32 heads, 256 causal tiles) and `f8k` (8,192, 16 heads, 256 tiles).
- **The GEMM's shape** (`g`): 384 threads, 230,400 bytes, four 48 KiB stages, two MMA warps of 4 M = 256 N = 256 MMAs per stage, 10 hand-back arrivals, and 512 tiles of 128 k steps over 8192² f16.
- **Launch:** both shapes launch one cluster per tile, one CTA per SM, and take tiles by `try_cancel`.
- **Arms:**
  - B is the kernel as written.
  - E adds E-reacquire.
  - G1 adds to E the relay after E's FULL wait (the pick's); G2 puts it after the fill's last operation instead; G3 on the MMA thread.
  - EP is E plus a 1,500-cycle spin where G1's relay sits.
  - H5 adds the `.release.cluster` hand-back with its `.acquire.cluster` wait.
  - RA makes the response waits `.acquire.cluster`.
  - H9 is RA plus E-mapa and E-b128.
  - ALL has every edit.
  - R is B's cubin loaded as a second module (the A/A control).
  - CAL is B with a tail spin of 1% of B's median launch time (the calibration).

A ratio is an arm's microseconds per launch over its adjacent B batch's, per round; intervals are 95% t intervals over 512 rounds. Each toolchain is read by its own controls, never pooled.

## Noise floor and calibration

**ptxas 13.3.73**

| bench | B median µs (beside E) | R over B (A/A) | sd per round | CAL over B | `tspin` cycles | clock (cycles/ns) | evidence |
|---|---:|---|---:|---|---:|---:|---|
| `f4k` | 97.70 | 0.9996 [0.9993, 0.9998] | 0.0033 | 1.0091 [1.0088, 1.0094] | 1687 | 1.814 | [13.3.73/f4k:31](13.3.73/f4k/summary.md?plain=1#L31), [13.3.73/f4k:32](13.3.73/f4k/summary.md?plain=1#L32) |
| `f8k` | 165.28 | 1.0004 [1.0001, 1.0007] | 0.0034 | 1.0096 [1.0093, 1.0099] | 2843 | 1.81801 | [13.3.73/f8k:31](13.3.73/f8k/summary.md?plain=1#L31), [13.3.73/f8k:32](13.3.73/f8k/summary.md?plain=1#L32) |
| `g` | 775.09 | 0.9993 [0.9983, 1.0003] | 0.0116 | 1.0117 [1.0105, 1.0130] | 9982 | 1.55165 | [13.3.73/g:34](13.3.73/g/summary.md?plain=1#L34), [13.3.73/g:35](13.3.73/g/summary.md?plain=1#L35) |

**ptxas 12.9.86**

| bench | B median µs (beside E) | R over B (A/A) | sd per round | CAL over B | `tspin` cycles | clock (cycles/ns) | evidence |
|---|---:|---|---:|---|---:|---:|---|
| `f4k` | 98.32 | 0.9998 [0.9995, 1.0001] | 0.0031 | 1.0092 [1.0089, 1.0095] | 1687 | 1.80671 | [12.9.86/f4k:31](12.9.86/f4k/summary.md?plain=1#L31), [12.9.86/f4k:32](12.9.86/f4k/summary.md?plain=1#L32) |
| `f8k` | 166.77 | 1.0007 [1.0004, 1.0011] | 0.0042 | 1.0091 [1.0087, 1.0094] | 2864 | 1.82385 | [12.9.86/f8k:31](12.9.86/f8k/summary.md?plain=1#L31), [12.9.86/f8k:32](12.9.86/f8k/summary.md?plain=1#L32) |
| `g` | 776.35 | 0.9999 [0.9987, 1.0012] | 0.0148 | 1.0102 [1.0091, 1.0114] | 10170 | 1.57328 | [12.9.86/g:34](12.9.86/g/summary.md?plain=1#L34), [12.9.86/g:35](12.9.86/g/summary.md?plain=1#L35) |

R's mean is within ±0.07% of 1 and its interval within [0.9983, 1.0012] in every cell; its interval's half-width is 0.025–0.035% at fa4's shape and 0.100–0.125% at the GEMM's. CAL's mean is 1.0091–1.0117 and its interval within [1.0087, 1.0130] in every cell; its lower end lies above 1 by at least seven times R's half-width. So the timer sees a 1% change at every shape.

**GPU samples** (`gpu.csv`, every 500 ms):
- Clock-event reason `0x4` (software power cap) appears in 33–39 of 38–43 samples per fa4 bench and in 82 of 87 per GEMM bench. The power's median and maximum per bench lie within 1,053–1,077 W.
- The SM clock's median is 1,882–1,927 MHz at fa4's shape and 1,372–1,380 MHz at the GEMM's.
- So every cell is `inc.` by the test's acceptance rule.
- Under a power cap a slower arm draws less power per unit time and may run at a higher clock, which would pull its ratio toward 1, so the capped prices may be low. That is an argument, not a measurement: the samples are 500 ms apart and a batch lasts 1.3–3.1 ms, so there is no clock reading per arm.
- The GEMM's calibration ran at 643–646 µs per launch and 1.55–1.57 cycles per ns (the warm check launch), against a timed B of about 775 µs and a sampled median of 1,372–1,380 MHz: the clock fell between the calibration and the timed rounds. CAL still reads 1.0102–1.0117 there.

## Prices

The price read for each arm is the edit's own: E over B, the relay placements and EP over E, H9 over RA, and the rest over B. Each cell gives the mean with its 95% interval, then its line in that bench's `summary.md`.

**ptxas 13.3.73**

| arm | price read | `f4k` | `f8k` | `g` |
|---|---|---|---|---|
| E | over B | 1.0019 [1.0017, 1.0022] ([13.3.73/f4k:23](13.3.73/f4k/summary.md?plain=1#L23)) | 1.0013 [1.0010, 1.0016] ([13.3.73/f8k:23](13.3.73/f8k/summary.md?plain=1#L23)) | 0.9987 [0.9974, 0.9999] ([13.3.73/g:25](13.3.73/g/summary.md?plain=1#L25)) |
| G1 | over E | 1.0983 [1.0979, 1.0988] ([13.3.73/f4k:24](13.3.73/f4k/summary.md?plain=1#L24)) | 1.0936 [1.0931, 1.0941] ([13.3.73/f8k:24](13.3.73/f8k/summary.md?plain=1#L24)) | 1.3450 [1.3427, 1.3473] ([13.3.73/g:26](13.3.73/g/summary.md?plain=1#L26)) |
| G2 | over E | 1.2204 [1.2198, 1.2210] ([13.3.73/f4k:25](13.3.73/f4k/summary.md?plain=1#L25)) | 1.2213 [1.2206, 1.2220] ([13.3.73/f8k:25](13.3.73/f8k/summary.md?plain=1#L25)) | 1.5767 [1.5739, 1.5794] ([13.3.73/g:27](13.3.73/g/summary.md?plain=1#L27)) |
| G3 | over E | 1.2366 [1.2360, 1.2371] ([13.3.73/f4k:26](13.3.73/f4k/summary.md?plain=1#L26)) | 1.2513 [1.2507, 1.2519] ([13.3.73/f8k:26](13.3.73/f8k/summary.md?plain=1#L26)) | 1.6649 [1.6619, 1.6680] ([13.3.73/g:28](13.3.73/g/summary.md?plain=1#L28)) |
| EP | over E | 1.5921 [1.5914, 1.5929] ([13.3.73/f4k:27](13.3.73/f4k/summary.md?plain=1#L27)) | 1.6934 [1.6925, 1.6943] ([13.3.73/f8k:27](13.3.73/f8k/summary.md?plain=1#L27)) | 1.6447 [1.6416, 1.6479] ([13.3.73/g:29](13.3.73/g/summary.md?plain=1#L29)) |
| H5 | over B | 1.0096 [1.0093, 1.0099] ([13.3.73/f4k:28](13.3.73/f4k/summary.md?plain=1#L28)) | 1.0050 [1.0047, 1.0053] ([13.3.73/f8k:28](13.3.73/f8k/summary.md?plain=1#L28)) | 1.0024 [1.0015, 1.0034] ([13.3.73/g:30](13.3.73/g/summary.md?plain=1#L30)) |
| H5 | over R | 1.0101 [1.0097, 1.0105] ([13.3.73/f4k:28](13.3.73/f4k/summary.md?plain=1#L28)) | 1.0046 [1.0042, 1.0051] ([13.3.73/f8k:28](13.3.73/f8k/summary.md?plain=1#L28)) | 1.0032 [1.0018, 1.0047] ([13.3.73/g:30](13.3.73/g/summary.md?plain=1#L30)) |
| RA | over B | 0.9996 [0.9994, 0.9999] ([13.3.73/f4k:29](13.3.73/f4k/summary.md?plain=1#L29)) | 1.0004 [1.0001, 1.0006] ([13.3.73/f8k:29](13.3.73/f8k/summary.md?plain=1#L29)) | 0.9998 [0.9989, 1.0008] ([13.3.73/g:31](13.3.73/g/summary.md?plain=1#L31)) |
| H9 | over RA | — | — | 1.0008 [0.9994, 1.0021] ([13.3.73/g:32](13.3.73/g/summary.md?plain=1#L32)) |
| H9 | over B | — | — | 1.0005 [0.9995, 1.0015] ([13.3.73/g:32](13.3.73/g/summary.md?plain=1#L32)) |
| ALL | over B | 1.1149 [1.1144, 1.1153] ([13.3.73/f4k:30](13.3.73/f4k/summary.md?plain=1#L30)) | 1.1025 [1.1021, 1.1029] ([13.3.73/f8k:30](13.3.73/f8k/summary.md?plain=1#L30)) | 1.3542 [1.3524, 1.3560] ([13.3.73/g:33](13.3.73/g/summary.md?plain=1#L33)) |

**ptxas 12.9.86**

| arm | price read | `f4k` | `f8k` | `g` |
|---|---|---|---|---|
| E | over B | 1.0018 [1.0015, 1.0021] ([12.9.86/f4k:23](12.9.86/f4k/summary.md?plain=1#L23)) | 1.0008 [1.0004, 1.0011] ([12.9.86/f8k:23](12.9.86/f8k/summary.md?plain=1#L23)) | 0.9993 [0.9983, 1.0002] ([12.9.86/g:25](12.9.86/g/summary.md?plain=1#L25)) |
| G1 | over E | 1.0909 [1.0904, 1.0914] ([12.9.86/f4k:24](12.9.86/f4k/summary.md?plain=1#L24)) | 1.0829 [1.0824, 1.0834] ([12.9.86/f8k:24](12.9.86/f8k/summary.md?plain=1#L24)) | 1.3397 [1.3378, 1.3416] ([12.9.86/g:26](12.9.86/g/summary.md?plain=1#L26)) |
| G2 | over E | 1.2127 [1.2121, 1.2134] ([12.9.86/f4k:25](12.9.86/f4k/summary.md?plain=1#L25)) | 1.2143 [1.2136, 1.2150] ([12.9.86/f8k:25](12.9.86/f8k/summary.md?plain=1#L25)) | 1.5740 [1.5715, 1.5765] ([12.9.86/g:27](12.9.86/g/summary.md?plain=1#L27)) |
| G3 | over E | 1.2243 [1.2237, 1.2248] ([12.9.86/f4k:26](12.9.86/f4k/summary.md?plain=1#L26)) | 1.2346 [1.2340, 1.2353] ([12.9.86/f8k:26](12.9.86/f8k/summary.md?plain=1#L26)) | 1.6604 [1.6578, 1.6630] ([12.9.86/g:28](12.9.86/g/summary.md?plain=1#L28)) |
| EP | over E | 1.5971 [1.5964, 1.5978] ([12.9.86/f4k:27](12.9.86/f4k/summary.md?plain=1#L27)) | 1.6961 [1.6952, 1.6971] ([12.9.86/f8k:27](12.9.86/f8k/summary.md?plain=1#L27)) | 1.6503 [1.6474, 1.6533] ([12.9.86/g:29](12.9.86/g/summary.md?plain=1#L29)) |
| H5 | over B | 1.0122 [1.0119, 1.0125] ([12.9.86/f4k:28](12.9.86/f4k/summary.md?plain=1#L28)) | 1.0058 [1.0055, 1.0061] ([12.9.86/f8k:28](12.9.86/f8k/summary.md?plain=1#L28)) | 0.9996 [0.9984, 1.0007] ([12.9.86/g:30](12.9.86/g/summary.md?plain=1#L30)) |
| H5 | over R | 1.0124 [1.0120, 1.0128] ([12.9.86/f4k:28](12.9.86/f4k/summary.md?plain=1#L28)) | 1.0051 [1.0046, 1.0056] ([12.9.86/f8k:28](12.9.86/f8k/summary.md?plain=1#L28)) | 0.9999 [0.9981, 1.0016] ([12.9.86/g:30](12.9.86/g/summary.md?plain=1#L30)) |
| RA | over B | 0.9990 [0.9986, 0.9993] ([12.9.86/f4k:29](12.9.86/f4k/summary.md?plain=1#L29)) | 0.9999 [0.9995, 1.0002] ([12.9.86/f8k:29](12.9.86/f8k/summary.md?plain=1#L29)) | 0.9990 [0.9980, 0.9999] ([12.9.86/g:31](12.9.86/g/summary.md?plain=1#L31)) |
| H9 | over RA | — | — | 1.0017 [1.0004, 1.0030] ([12.9.86/g:32](12.9.86/g/summary.md?plain=1#L32)) |
| H9 | over B | — | — | 1.0006 [0.9996, 1.0015] ([12.9.86/g:32](12.9.86/g/summary.md?plain=1#L32)) |
| ALL | over B | 1.1061 [1.1056, 1.1065] ([12.9.86/f4k:30](12.9.86/f4k/summary.md?plain=1#L30)) | 1.0905 [1.0901, 1.0909] ([12.9.86/f8k:30](12.9.86/f8k/summary.md?plain=1#L30)) | 1.3531 [1.3514, 1.3548] ([12.9.86/g:33](12.9.86/g/summary.md?plain=1#L33)) |

## Against the predictions (stated before the run, in the test's README)

- **Met:**
  - R within ±0.3% in every cell.
  - CAL at 1.008–1.012 in every cell (1.0091–1.0117), its interval inside the test's [1.005, 1.015] band.
  - E at 1.000–1.02 at fa4's shape (1.0008–1.0019).
  - EP at 1.3–1.8 in every cell: 1.59–1.70.
  - H5: f8k ≤ 1.01 (1.0050, 1.0058), f4k ≤ 1.015 (1.0096, 1.0122) and g ≤ 1.003 (1.0024, 0.9996).
  - RA at 0.997–1.003.
  - The checks: every arm `ok=1` before and after timing in every bench (23 or 25 lines each).
  - `t516_shape` 0 on fa4's shape. It was also 0 at the GEMM's, where it might have been nonzero (see the SASS section).
- **Failed:**
  - G1 over E: predicted ≤ 1.01 at fa4's shape and 1.00–1.03 at the GEMM's, as the judge predicted ≤ 1%. Measured 1.083–1.098 and 1.340–1.345.
  - G2 over E: predicted within 1% of G1. Measured 1.213–1.221 at fa4's shape and 1.574–1.577 at the GEMM's: placing the fence right after the copies costs more.
  - G3 over E: predicted 1.00–1.05. Measured 1.22–1.25 and 1.66, within CTA2DSN1's ×1.2–2.
  - ALL over B: predicted ≤ 1.03 and ≤ 1.05. Measured 1.09–1.11 and 1.35, close to the product of G1, H5 and RA (within 1.3% in every cell).
  - E over B at the GEMM's shape: predicted 1.000–1.02, measured 0.9987 [0.9974, 0.9999] and 0.9993 [0.9983, 1.0002], just below the stated range and free by the 1% rule.
  - H5 at seqlen 4,096 against the judge's ≤ 1%: 1.0122 [1.0119, 1.0125] under 12.9.86 (above 1% by the rule) and 1.0096 [1.0093, 1.0099] over B, 1.0101 [1.0097, 1.0105] over R, under 13.3.73 (straddling). The test's own bound, ≤ 1.015, held.
  - H9 over RA under 12.9.86: predicted 0.999–1.001, measured 1.0017 [1.0004, 1.0030]. Its price over B is 1.0006 [0.9996, 1.0015], RA itself reads 0.9990 there, and the loops' opcodes are unchanged but for the acquire's own stall and `NOP` (below). So this reading is free by the 1% rule but just outside the stated range. Under 13.3.73 it is 1.0008 [0.9994, 1.0021], met.
- **Part 2 (the predictions in `../../tests/cta2-pair/README.md`):**
  - Met: on 12.9.86 every pair-only row had `queued>0`; `d_bar` and `d_hs` no fault, `foreign=0`, `overlaps=0`, `queued>0`; `d_early*` and `d_mma` outcome (iv); `d_cal` fired on both builds; `live_left=0` in every holder row (the pair-only rows do not print it).
  - Failed: `holder_beside` = `holders`, `pair_hold_timeouts=0` and `sm_mismatch=0` in `d_hsh` and `d_mmah`, so neither `d_mmah` firing nor `d_hsh`'s calibrated zero could be read.
- **What EP separates.** EP firing in every cell shows the ring is sensitive to producer latency at the relay's place, so G1's price is real, not a blind harness. G1's being below EP everywhere says the relay costs the producer less than a 1,500-cycle spin at the same place, under this load.

## HW-H9: the same values

**E-mapa.** Rank 0's FULL[0] address as each CTA's producer formed it is `0x408` in both ranks under both forms: B's generic `mapa.u64` path and H9's `mapa.shared::cluster.u32`. This holds under both builds ([13.3.73/g:18](13.3.73/g/summary.md?plain=1#L18), [12.9.86/g:18](12.9.86/g/summary.md?plain=1#L18)).

**E-b128.** Every role in both CTAs read the scheduler's cancel responses in the same order, in every arm, H9 included, before and after timing. The clusters' tiles together covered all 512 tiles exactly once ([13.3.73/g/checks.txt](13.3.73/g/checks.txt), [12.9.86/g/checks.txt](12.9.86/g/checks.txt)).

## SASS (static, `ptxas`)

Each build's `.audit` lists its counts, and every `MEMBAR.ALL.GPU` and `CCTL.IVALL` with its wait mask. Every audit is PASS.
- **G1's relay sites.** At fa4's shape G1 adds 9 `MEMBAR.ALL.GPU` over B, one per relay site: six fills, the KV drain and two Q drains. It also adds 18 `CCTL.IVALL`, two per `.acquire.cluster` EMPTY wait loop (its fast and slow paths). At the GEMM's shape it adds 2 and 4.
- **fa4's role dispatch is a jump table.** ptxas lowers it to `BRX` through the cubin's `.nv.constant2.probe`, which the audit reads. The GEMM's dispatch has no table.
- **The GEMM's one-lane `.acquire.cluster` waits** (the producer's EMPTY waits, the elected lanes' response waits, the scheduler's hand-back wait) compile to `@P CCTL.IVALL`. Each is guarded by its wait's own answer and waits on a scoreboard (masks 0x01–0x08), not T516's shape. `t516_shape` is 0 in all 38 listings.
- **H9 against RA** ([13.3.73](13.3.73/h9-delta.txt), [12.9.86](12.9.86/h9-delta.txt); the delta files count opcodes only). The changes are three:
  - In the producer's prologue, the generic path's `S2UR SR_SWINHI` and 64-bit arithmetic become one `UIADD3`. Under 12.9.86 two uniform registers (`UR28`, `UR29`) also swap, throughout the listing.
  - Each of the four response reads (after its `.acquire.cluster` wait) is one `LDS.128` in both, but RA's `ld.acquire.cta.shared.b128` carries one more stall cycle in its control word and is followed by a `NOP`, both gone in H9's weak `ld.shared.b128` (13.3.73 at `0bb0`: `0x000e640008000c00` against `0x000e620008000c00`; the same at all four sites in both builds).
  - The function's end-padding `NOP`s change (two more in H9 under 13.3.73, three under 12.9.86), so the delta's net `NOP` counts are −2 and −1.
- **Registers and spills.** Registers are 60 (13.3.73) and 62 (12.9.86) at fa4's shape, 54 at the GEMM's, with no spills.

## T1447's Part 2 rerun

The rows are `../cta2-pair`'s `d_*`, patched as T1447 asked:
- `.maxnreg 168`, and residency checked by registers;
- a per-SM `live` count read at each holder's grant;
- in holder rows, pair CTAs holding their users up to 0.5 s until every holder has started;
- the timers gated on a volatile shared load (T987).

Each row ran 30 s. The table gives each row's `total` line in its `.out`.

| ptxas | row | pairs | queued | overlaps | foreign (r0 / r1) | early_ret_after_late_issue | holders: beside / pair_hold_timeouts / sm_mismatch | line |
|---|---|---:|---:|---:|---|---:|---|---|
| 13.3.73 | `d_bar` | 7,916,668 | 7,916,668 | 0 | 0 / 0 | 7,916,668 | — | [6](cta2-pair/13.3.73/cta2-pair-d_bar.out#L6) |
| 13.3.73 | `d_hs` | 7,866,348 | 7,866,348 | 0 | 0 / 0 | 7,866,348 | — | [6](cta2-pair/13.3.73/cta2-pair-d_hs.out#L6) |
| 13.3.73 | `d_early0` | 7,931,172 | 7,931,172 | 0 | 0 / 0 | 0 | — | [6](cta2-pair/13.3.73/cta2-pair-d_early0.out#L6) |
| 13.3.73 | `d_early1` | 7,939,904 | 7,939,904 | 0 | 0 / 0 | 0 | — | [6](cta2-pair/13.3.73/cta2-pair-d_early1.out#L6) |
| 13.3.73 | `d_mma` | 8,004,432 | 8,004,432 | 0 | 0 / 0 | 0 | — | [6](cta2-pair/13.3.73/cta2-pair-d_mma.out#L6) |
| 13.3.73 | `d_hsh` | 4,440 | 3,840 | 0 | 0 / 0 | 4,440 | 0 / 8,880 / 7,680 of 8,880 | [11](cta2-pair/13.3.73/cta2-pair-d_hsh.out#L11), [12](cta2-pair/13.3.73/cta2-pair-d_hsh.out#L12) |
| 13.3.73 | `d_mmah` | 4,440 | 3,724 | 0 | 0 / 0 | 0 | 0 / 8,880 / 7,448 of 8,880 | [11](cta2-pair/13.3.73/cta2-pair-d_mmah.out#L11), [12](cta2-pair/13.3.73/cta2-pair-d_mmah.out#L12) |
| 13.3.73 | `d_cal` | 11,065,664 | 0 | 11,065,664 | 19,967,638,941,184 / 19,934,537,481,216 | 5,904,930 | — | [6](cta2-pair/13.3.73/cta2-pair-d_cal.out#L6) |
| 12.9.86 | `d_bar` | 7,872,712 | 7,872,712 | 0 | 0 / 0 | 7,872,712 | — | [6](cta2-pair/12.9.86/cta2-pair-d_bar.out#L6) |
| 12.9.86 | `d_hs` | 7,977,348 | 7,977,348 | 0 | 0 / 0 | 7,977,348 | — | [6](cta2-pair/12.9.86/cta2-pair-d_hs.out#L6) |
| 12.9.86 | `d_early0` | 7,846,220 | 7,846,220 | 0 | 0 / 0 | 0 | — | [6](cta2-pair/12.9.86/cta2-pair-d_early0.out#L6) |
| 12.9.86 | `d_early1` | 7,985,488 | 7,985,488 | 0 | 0 / 0 | 0 | — | [6](cta2-pair/12.9.86/cta2-pair-d_early1.out#L6) |
| 12.9.86 | `d_mma` | 7,944,492 | 7,944,492 | 0 | 0 / 0 | 0 | — | [6](cta2-pair/12.9.86/cta2-pair-d_mma.out#L6) |
| 12.9.86 | `d_hsh` | 4,440 | 3,724 | 0 | 0 / 0 | 4,440 | 0 / 8,880 / 7,448 of 8,880 | [11](cta2-pair/12.9.86/cta2-pair-d_hsh.out#L11), [12](cta2-pair/12.9.86/cta2-pair-d_hsh.out#L12) |
| 12.9.86 | `d_mmah` | 4,440 | 3,829 | 0 | 0 / 0 | 0 | 0 / 8,880 / 7,658 of 8,880 | [11](cta2-pair/12.9.86/cta2-pair-d_mmah.out#L11), [12](cta2-pair/12.9.86/cta2-pair-d_mmah.out#L12) |
| 12.9.86 | `d_cal` | 11,029,996 | 0 | 11,029,996 | 19,975,347,864,576 / 19,939,200,409,600 | 1,862,909 | — | [6](cta2-pair/12.9.86/cta2-pair-d_cal.out#L6) |

Every row has `row_exit=0`, `undone=0`, `same_sm=0` and no fault, and every holder row `live_left=0` (only holder rows print it).

**Geometry check** (each `.out`'s geometry line):
- **Pair-only rows:** two pair CTAs per SM, each of 99,328 bytes and 26,880 registers.
- **Holder rows:** one pair CTA (123,904 bytes, 26,880 registers) and one holder (82,944 bytes, 21,504 registers) per SM. Together they take 206,848 of 233,472 bytes and 48,384 of 65,536 registers.

**Did 12.9.86's pair rows queue?** Yes. With the cap, 12.9.86's Part 2 kernel used 168 registers and fit two CTAs per SM: `queued` equals `pairs` in every pair-only row. In T1447 it had no opportunity at all.

**Did `d_mmah` fire? Is `d_hsh`'s zero calibrated now?** No to both: the holder rows are void. No holder was granted while a pair CTA was live on its SM (`holder_beside=0` of 8,880 per row). Every pair CTA's 0.5 s hold for the holders timed out (8,880 of 8,880), so the holders never all started while the pairs held their columns. And 7,448–7,680 of 8,880 SM-launches did not show one pair CTA and one holder.

`queued` in these rows counts later holders queued behind earlier ones on the same SM, which `sm_mismatch` allows. It is not evidence of holders beside pairs: in all four holder rows `sm_mismatch` is exactly 2 × `queued` (7,680 = 2 × 3,840; 7,448 = 2 × 3,724; 7,448 = 2 × 3,724; 7,658 = 2 × 3,829), as in T1447, and their `queued_wait_ns` medians, about 155 µs, are far below the 0.5 s hold.

Registers and shared memory fit by footprint, so neither explains why the second kernel's CTAs did not land beside the first's. The cause is not established. A candidate the test never set is each SM's shared-memory carveout, which the pair kernel's 120 KiB request may have fixed below the 202 KiB the pair and holder need; `CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT` = 100 on both kernels would test it.

**The handshake and the detector.** The hazard FA4's handshake guards still has no witness:
- Freeing one rank early, while its peer used its own columns (`d_early*`) or while the leader's 64 paired MMAs wrote both CTAs' columns (`d_mma`), gave outcome (iv) on both builds: no fault, overlap or foreign word.
- In `d_mma` the follower's dealloc returned 6.75–7.36 µs before the leader issued its own ([13.3.73 L11](cta2-pair/13.3.73/cta2-pair-d_mma.out#L11), [12.9.86 L11](cta2-pair/12.9.86/cta2-pair-d_mma.out#L11)). With the T987 timer gate in place, every dealloc took 64–192 ns (64–160 outside `d_cal`).
- `d_cal` fired on both builds: every regranted pair overwrote columns still in use. So `d_hs`'s and `d_bar`'s zeros are calibrated against a blind detector, now on 12.9.86 too, but not against the handshake's hazard.

## Limits

- **Reduced copies, not the kernels.** The bound argument covers the ring's edits only. fa4-2cta's relay price needs the kernel run, and H5's carries no bound in either direction.
- **The data and layouts are for timing only.** No output is checked against a reference. The checks are the protocol's: coverage, the responses and the counts.
- **One B300**, power-capped throughout; cubins from ptxas 13.3.73 and 12.9.86, no JIT.
- **Not tried:** cheaper relay routes than the three placements, such as a dedicated relay warp, or a relay per several fills where the ring allows.
