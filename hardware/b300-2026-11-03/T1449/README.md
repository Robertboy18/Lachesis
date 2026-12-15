# T1449 (cta2-price, B300): the odd ring's relay on a warp of its own, and the holder rows with the carveout

**Result.** The odd CTA's ring relay (the two-CTA pick's G1) was moved off the producer onto an added warp in the even CTA. That warp waits each fill's FULL and relays `.release.cluster`. The test is a reduced copy of each kernel's own protocol ([the test's README](../../tests/cta2-price/README.md), at `f49e274d4`).
- **The relay warp alone (G4) is not free.** Over E-reacquire it reads ×1.0233–1.0236 at `fa4-clc-causal-2cta`'s shape under 13.3.73 and ×1.0309–1.0333 under 12.9.86. That is a quarter to a third of the producer relay's cost (G1, ×1.096–1.103 in the same run), and G4 over G1 is 0.932–0.941 round by round.
  - At the GEMM's shape G4 reads ×1.26–1.28, close to G1's ×1.31–1.38.
  - Its relays' fences themselves cost this: G4 over EW, the same warp with fence-free default arrives, is ×1.022–1.036 at fa4's shape and ×1.26–1.28 at the GEMM's. EW itself is free at fa4's shape (×0.997–1.002 over E).
- **One fence for two relays (G6) is free at fa4's shape:** ×0.9989–1.0034 over E under both ptxas, and 0.969–0.980 of G4 round by round.
  - At the GEMM's shape G6 reads ×1.013 [1.001, 1.025] (12.9.86) and ×1.051 [1.013, 1.089] (13.3.73) over E, and 0.78–0.82 of G4 (medians). Both GEMM benches failed their calibration, so whether G6 is under 1% there is not decided.
- **The relay warp carrying E-reacquire too (G5) costs more than G4:** ×1.056–1.082 over B at fa4's shape and ×1.63–1.81 at the GEMM's. Its slow relays now hold up the even producer as well.
- **The GEMM benches have no calibration.** Another compute process, a vLLM engine, was on the GPU at the start of every bench from 13.3.73's `f8k` on (`apps.txt` is sampled only there; the holder rows have no sample).
  - At fa4's shape the A/A control and the 1% calibration held in every cell: R within 0.9992–1.0012, CAL ×1.0086–1.0094.
  - At the GEMM's shape they failed under both ptxas: R ×1.010 and ×1.037 with sd per round 0.08 and 0.28, CAL ×1.033 and ×1.081. So the GEMM readings resolve large prices (G4's, G5's, G1's) but not 1%.
- **The holder rows worked.** With the shared-memory carveout set to 100 on both kernels, every holder was granted beside a live pair CTA on its SM (`holder_beside` = `holders`, 7.59M–7.73M per row), with no hold timeout and no SM mismatch.
  - `d_mmah` fired in every pair: `overlaps` = `pairs` (3.79M–3.87M), and holders read 1.79e11–1.83e11 foreign words.
  - `d_hsh`, FA4's dealloc handshake, read `holder_foreign=0` and `overlaps=0` in 3.81M–3.85M pairs on both builds.
  - FA4's handshake therefore has its calibrated zero: the hazard it guards is witnessed here, and the handshake prevents it.

**What it supports for G1, D174, and register finding.**
- **At fa4's shape a scope-keeping relay is free in the reduced copy, but only batched (G6), and only by the probe's measure.**
  - Taking a free G6 as G1's route needs a model reading the test's README names: that a `.relaxed.cluster` mbarrier arrive-on after `fence.acq_rel.cluster` is PTX's fence-then-strong-write release pattern (S:7147–7160).
  - It also needs the added warp's register cost, which this test cannot see.
- **HWCTA5 found that ptxas sizes a `setmaxnreg` kernel's entry count for whole warpgroups.**
  - At 544 threads and `.maxnreg 120`, `fa4-clc-causal-2cta` gets 96 registers at entry.
  - The only plan the kernel then admits gives its softmax 128 registers, not 192: the relay warp costs the softmax 64 registers, not the 16 this test's README assumed.
  - This run's own register check agrees: ptxas reports 96 registers at entry for the captured kernel at those limits under both builds (`regcheck.txt`, below).
  - So the 176 and 184 plans this test assembled were infeasible: their softmax `setmaxnreg.inc` could never return, and their spill bytes price nothing.
  - **This changes the reading.** A probe price at most 1% does not make the relay-warp route cheap for fa4. The route's fa4 price is the whole kernel's with its softmax at 128 registers, which whole-kernel W and G4 arms are built to measure (not yet run). This test is silent on it.
- **At the GEMM's shape the question stands.**
  - G4 costs about ×1.26.
  - G6's reading is not resolved at 1% (the uncalibrated benches).
  - The added warp's register cost is unknown. At 416 threads the GEMM's entry count would be sized for four whole warpgroups if TxVerify's GEMM uses `setmaxnreg`, and it is not built here.
- **So D174's question is not removed by this record.** For fa4 it waits on whole-kernel W and G4. For the GEMM it arises as T1448 found, with G6 the one route left to price on a quiet GPU.

**Status.**
- **Prices:** `sm_103a`, one run under offline ptxas 13.3.73 and 12.9.86. Every cell is `inc.` for clock-event reason `0x4` (power cap). The GEMM cells are also uncalibrated (shared GPU).
- **HW (functional):**
  - every arm's response and coverage checks, before and after timing, in every bench;
  - the added warp's responses and its FULL waits, one per fill;
  - E-mapa's two forms give one address.
- **`ptxas` (static lowering):** the SASS facts below.
- **Part 2:**
  - **HW+:** `d_mmah`, the witness.
  - **HW0, calibrated:** `d_hsh`, FA4's handshake.

**Run.** November 25, 2026, 08:48–08:57 by our account (the benches' GPU samples run from 08:49:05 to 08:54:58 on the host's clock), one B300 (148 SMs, driver 13040).
- **Source:** `hardware/tests/cta2-price/` at `f49e274d4`, with `hardware/tests/cta2-pair/` patched there for the holder rows.
- **Command:** its `go.sh` with defaults (two toolchains, three benches each, 512 rounds per bench, then `d_hsh` and `d_mmah` for 30 s each), with `REGCHECK_PTX` naming `fa4-clc-causal-2cta`'s captured PTX (`6712093b2`).
- **Outcome:** the preflight passed all 58 builds and rows (27 builds per toolchain and two rows each), and the run exited 0 ([log](price.out)).
- **The shared GPU:** `apps.txt`, taken at each bench's start, is empty for 13.3.73's `f4k`. From 13.3.73's `f8k` on, it lists one other compute process (`VLLM::EngineCore`). The test needs one free B300 and did not have it.

The archive:
- per toolchain, every build's PTX, cubin, SASS and audit, `h9-delta.txt` and `regcheck.txt`;
- per bench, `summary.md`, `timing.csv`, `checks.txt`, `bench.out`, `gpu.csv` and `apps.txt`;
- the holder rows' files under `cta2-pair/`;
- the manifest [sha256.txt](sha256.txt).

Checks on the archive:
- Every archived PTX equals the source's preprocessed text at `f49e274d4`, whitespace and blank lines apart (54 of 54).
- The holder rows' PTX (`cta2-pair/<version>/cta2-pair-<row>.ptx`) is byte-identical to T1448's; between T1448's source and `f49e274d4` only `../../tests/cta2-pair/harness.cpp`'s carveout lines changed for these rows.
- `price.py` rerun on each `timing.csv` reproduces each `summary.md` exactly.

**Geometry.** [T1448](../T1448/README.md) gives the shapes, benches and T1448's arms. The arms new here, all in the even CTA, are these:
- **The added warp:** fa4's warp 16 (544 threads, `.maxnreg` 120) and the GEMM's warp 12 (416 threads, `.maxnreg` 152). It waits every fill's FULL in the producer's order, as the MMA warp does, and reads and hands back the responses.
- **G4:** E plus the added warp, which relays each fill `.release.cluster` to the odd CTA's EMPTY right after its FULL wait.
- **EW:** G4 with those relays as default `.release.cta` remote arrives, which emit no fence (the control).
- **G5:** G4 without E's producer wait. The warp first also arrives `.release.cta` on the even CTA's EMPTY.
- **G6:** E plus the added warp relaying fills in pairs: both FULL waits, then one `fence.acq_rel.cluster` and two `mbarrier.arrive.relaxed.cluster`.

The probe uses 54–62 registers in every arm (`regs=` in each `bench.out`; no `local_bytes`), so the lower caps do not bind it.

## Noise floor and calibration

**ptxas 13.3.73**

| bench | B median µs (beside E) | R over B (A/A) | sd per round | CAL over B | `tspin` cycles | clock (cycles/ns) | timer sees 1% | evidence |
|---|---:|---|---:|---|---:|---:|---|---|
| `f4k` | 97.30 | 0.9996 [0.9992, 1.0000] | 0.0050 | 1.0091 [1.0088, 1.0095] | 1683 | 1.81518 | yes | [13.3.73/f4k:22](13.3.73/f4k/summary.md?plain=1#L22), [13.3.73/f4k:23](13.3.73/f4k/summary.md?plain=1#L23) |
| `f8k` | 162.54 | 1.0002 [0.9992, 1.0012] | 0.0114 | 1.0094 [1.0090, 1.0099] | 2898 | 1.85063 | yes | [13.3.73/f8k:22](13.3.73/f8k/summary.md?plain=1#L22), [13.3.73/f8k:23](13.3.73/f8k/summary.md?plain=1#L23) |
| `g` | 1300.04 | 1.0371 [1.0129, 1.0613] | 0.2787 | 1.0805 [1.0541, 1.1070] | 12185 | 1.6234 | **no** | [13.3.73/g:24](13.3.73/g/summary.md?plain=1#L24), [13.3.73/g:25](13.3.73/g/summary.md?plain=1#L25) |

**ptxas 12.9.86**

| bench | B median µs (beside E) | R over B (A/A) | sd per round | CAL over B | `tspin` cycles | clock (cycles/ns) | timer sees 1% | evidence |
|---|---:|---|---:|---|---:|---:|---|---|
| `f4k` | 92.80 | 1.0001 [0.9995, 1.0006] | 0.0059 | 1.0089 [1.0085, 1.0093] | 1704 | 1.82859 | yes | [12.9.86/f4k:22](12.9.86/f4k/summary.md?plain=1#L22), [12.9.86/f4k:23](12.9.86/f4k/summary.md?plain=1#L23) |
| `f8k` | 156.20 | 1.0000 [0.9996, 1.0004] | 0.0044 | 1.0086 [1.0081, 1.0091] | 2917 | 1.83812 | yes | [12.9.86/f8k:22](12.9.86/f8k/summary.md?plain=1#L22), [12.9.86/f8k:23](12.9.86/f8k/summary.md?plain=1#L23) |
| `g` | 785.07 | 1.0097 [1.0026, 1.0167] | 0.0813 | 1.0332 [1.0243, 1.0422] | 21443 | 1.65548 | **no** | [12.9.86/g:24](12.9.86/g/summary.md?plain=1#L24), [12.9.86/g:25](12.9.86/g/summary.md?plain=1#L25) |

- **At fa4's shape** R's mean is within ±0.04% of 1 and CAL reads ×1.0086–1.0094, inside the test's [1.005, 1.015] band, in all four cells. The timer sees 1% there.
- **At the GEMM's shape** neither holds under either ptxas, so its prices are read only where they are far from 1.
  - R reads ×1.0371 [1.0129, 1.0613] (13.3.73) and ×1.0097 [1.0026, 1.0167] (12.9.86), with sd per round 0.28 and 0.08 against T1448's 0.012–0.015.
  - CAL reads ×1.081 and ×1.033.
  - B's launch took 750 and 1,295 µs at the calibration against T1448's 643–646, and B's median beside E is 1,300.04 µs under 13.3.73.

**GPU samples** (`gpu.csv`, every 500 ms):
- Clock-event reason `0x4` (software power cap) appears in 52 of 57 and 49 of 54 samples (13.3.73's `f4k`, `f8k`), 43 of 112 and 30 of 104 (12.9.86's), and 206 of 210 and 146 of 162 in the GEMM benches. The power's median is 1,039–1,059 W.
- The SM clock's median is 1,912–2,032 MHz at fa4's shape. At the GEMM's it is 1,942 MHz under 13.3.73 and 1,518.5 MHz under 12.9.86, against T1448's 1,372–1,380.
- Every cell is `inc.` by the test's rule.
- The other process (`apps.txt`) is the likeliest cause of the GEMM benches' noise. That is an argument: its activity was not sampled, and three fa4 benches with it at their start kept their controls.
- 13.3.73's `f4k`, the one bench whose start showed no other process, gives the same fa4 readings as the other three cells, EP apart (it replicated only there).

## Prices: the relay warp

Each cell gives the mean with its 95% t interval over 512 rounds, then its line in that bench's `summary.md`. The round-by-round rows are a ratio of the two arms' own ratios, from `summary.md`'s route table.

**ptxas 13.3.73**

| arm | price read | `f4k` | `f8k` | `g` |
|---|---|---|---|---|
| EW | over E | 1.0015 [1.0009, 1.0022] ([13.3.73/f4k:35](13.3.73/f4k/summary.md?plain=1#L35)) | 0.9969 [0.9958, 0.9979] ([13.3.73/f8k:35](13.3.73/f8k/summary.md?plain=1#L35)) | 1.0783 [1.0360, 1.1206] ([13.3.73/g:38](13.3.73/g/summary.md?plain=1#L38)) |
| G4 | over E | 1.0236 [1.0229, 1.0243] ([13.3.73/f4k:36](13.3.73/f4k/summary.md?plain=1#L36)) | 1.0233 [1.0227, 1.0239] ([13.3.73/f8k:36](13.3.73/f8k/summary.md?plain=1#L36)) | 1.2807 [1.2380, 1.3233] ([13.3.73/g:39](13.3.73/g/summary.md?plain=1#L39)) |
| G4 | over B | 1.0257 [1.0252, 1.0262] ([13.3.73/f4k:36](13.3.73/f4k/summary.md?plain=1#L36)) | 1.0245 [1.0240, 1.0250] ([13.3.73/f8k:36](13.3.73/f8k/summary.md?plain=1#L36)) | 1.2519 [1.2236, 1.2802] ([13.3.73/g:39](13.3.73/g/summary.md?plain=1#L39)) |
| G5 | over B | 1.0617 [1.0611, 1.0622] ([13.3.73/f4k:37](13.3.73/f4k/summary.md?plain=1#L37)) | 1.0563 [1.0556, 1.0570] ([13.3.73/f8k:37](13.3.73/f8k/summary.md?plain=1#L37)) | 1.8057 [1.7617, 1.8497] ([13.3.73/g:40](13.3.73/g/summary.md?plain=1#L40)) |
| G6 | over E | 1.0034 [1.0029, 1.0039] ([13.3.73/f4k:38](13.3.73/f4k/summary.md?plain=1#L38)) | 0.9989 [0.9980, 0.9998] ([13.3.73/f8k:38](13.3.73/f8k/summary.md?plain=1#L38)) | 1.0508 [1.0131, 1.0886] ([13.3.73/g:41](13.3.73/g/summary.md?plain=1#L41)) |
| G6 | over B | 1.0055 [1.0051, 1.0058] ([13.3.73/f4k:38](13.3.73/f4k/summary.md?plain=1#L38)) | 1.0001 [0.9992, 1.0009] ([13.3.73/f8k:38](13.3.73/f8k/summary.md?plain=1#L38)) | 1.0249 [1.0000, 1.0499] ([13.3.73/g:41](13.3.73/g/summary.md?plain=1#L41)) |
| G4 | over EW (round by round) | 1.0220 [1.0214, 1.0227] ([13.3.73/f4k:44](13.3.73/f4k/summary.md?plain=1#L44)) | 1.0267 [1.0256, 1.0277] ([13.3.73/f8k:44](13.3.73/f8k/summary.md?plain=1#L44)) | 1.2767 [1.2396, 1.3138] ([13.3.73/g:47](13.3.73/g/summary.md?plain=1#L47)) |
| G4 | over G1 (round by round) | 0.9324 [0.9317, 0.9331] ([13.3.73/f4k:45](13.3.73/f4k/summary.md?plain=1#L45)) | 0.9334 [0.9327, 0.9340] ([13.3.73/f8k:45](13.3.73/f8k/summary.md?plain=1#L45)) | 1.0265 [0.9934, 1.0596] ([13.3.73/g:48](13.3.73/g/summary.md?plain=1#L48)) |
| G5 | over G1 (round by round) | 0.9651 [0.9644, 0.9657] ([13.3.73/f4k:46](13.3.73/f4k/summary.md?plain=1#L46)) | 0.9623 [0.9616, 0.9631] ([13.3.73/f8k:46](13.3.73/f8k/summary.md?plain=1#L46)) | 1.4735 [1.4274, 1.5195] ([13.3.73/g:49](13.3.73/g/summary.md?plain=1#L49)) |
| G6 | over G4 (round by round) | 0.9803 [0.9797, 0.9809] ([13.3.73/f4k:47](13.3.73/f4k/summary.md?plain=1#L47)) | 0.9762 [0.9752, 0.9771] ([13.3.73/f8k:47](13.3.73/f8k/summary.md?plain=1#L47)) | 0.8843 [0.8518, 0.9167] ([13.3.73/g:50](13.3.73/g/summary.md?plain=1#L50)) |

**ptxas 12.9.86**

| arm | price read | `f4k` | `f8k` | `g` |
|---|---|---|---|---|
| EW | over E | 0.9975 [0.9969, 0.9981] ([12.9.86/f4k:35](12.9.86/f4k/summary.md?plain=1#L35)) | 0.9984 [0.9979, 0.9990] ([12.9.86/f8k:35](12.9.86/f8k/summary.md?plain=1#L35)) | 1.0040 [0.9930, 1.0149] ([12.9.86/g:38](12.9.86/g/summary.md?plain=1#L38)) |
| G4 | over E | 1.0333 [1.0325, 1.0340] ([12.9.86/f4k:36](12.9.86/f4k/summary.md?plain=1#L36)) | 1.0309 [1.0303, 1.0315] ([12.9.86/f8k:36](12.9.86/f8k/summary.md?plain=1#L36)) | 1.2630 [1.2489, 1.2770] ([12.9.86/g:39](12.9.86/g/summary.md?plain=1#L39)) |
| G4 | over B | 1.0352 [1.0346, 1.0358] ([12.9.86/f4k:36](12.9.86/f4k/summary.md?plain=1#L36)) | 1.0328 [1.0324, 1.0333] ([12.9.86/f8k:36](12.9.86/f8k/summary.md?plain=1#L36)) | 1.2609 [1.2507, 1.2710] ([12.9.86/g:39](12.9.86/g/summary.md?plain=1#L39)) |
| G5 | over B | 1.0823 [1.0816, 1.0830] ([12.9.86/f4k:37](12.9.86/f4k/summary.md?plain=1#L37)) | 1.0774 [1.0768, 1.0781] ([12.9.86/f8k:37](12.9.86/f8k/summary.md?plain=1#L37)) | 1.6282 [1.6148, 1.6417] ([12.9.86/g:40](12.9.86/g/summary.md?plain=1#L40)) |
| G6 | over E | 1.0010 [1.0004, 1.0015] ([12.9.86/f4k:38](12.9.86/f4k/summary.md?plain=1#L38)) | 1.0002 [0.9996, 1.0007] ([12.9.86/f8k:38](12.9.86/f8k/summary.md?plain=1#L38)) | 1.0128 [1.0009, 1.0247] ([12.9.86/g:41](12.9.86/g/summary.md?plain=1#L41)) |
| G6 | over B | 1.0028 [1.0024, 1.0032] ([12.9.86/f4k:38](12.9.86/f4k/summary.md?plain=1#L38)) | 1.0020 [1.0016, 1.0024] ([12.9.86/f8k:38](12.9.86/f8k/summary.md?plain=1#L38)) | 1.0122 [1.0034, 1.0209] ([12.9.86/g:41](12.9.86/g/summary.md?plain=1#L41)) |
| G4 | over EW (round by round) | 1.0359 [1.0351, 1.0367] ([12.9.86/f4k:44](12.9.86/f4k/summary.md?plain=1#L44)) | 1.0326 [1.0319, 1.0332] ([12.9.86/f8k:44](12.9.86/f8k/summary.md?plain=1#L44)) | 1.2629 [1.2520, 1.2739] ([12.9.86/g:47](12.9.86/g/summary.md?plain=1#L47)) |
| G4 | over G1 (round by round) | 0.9368 [0.9360, 0.9376] ([12.9.86/f4k:45](12.9.86/f4k/summary.md?plain=1#L45)) | 0.9405 [0.9399, 0.9411] ([12.9.86/f8k:45](12.9.86/f8k/summary.md?plain=1#L45)) | 0.9302 [0.9165, 0.9440] ([12.9.86/g:48](12.9.86/g/summary.md?plain=1#L48)) |
| G5 | over G1 (round by round) | 0.9794 [0.9786, 0.9802] ([12.9.86/f4k:46](12.9.86/f4k/summary.md?plain=1#L46)) | 0.9811 [0.9804, 0.9818] ([12.9.86/f8k:46](12.9.86/f8k/summary.md?plain=1#L46)) | 1.1962 [1.1802, 1.2123] ([12.9.86/g:49](12.9.86/g/summary.md?plain=1#L49)) |
| G6 | over G4 (round by round) | 0.9688 [0.9680, 0.9695] ([12.9.86/f4k:47](12.9.86/f4k/summary.md?plain=1#L47)) | 0.9702 [0.9696, 0.9708] ([12.9.86/f8k:47](12.9.86/f8k/summary.md?plain=1#L47)) | 0.8101 [0.7995, 0.8207] ([12.9.86/g:50](12.9.86/g/summary.md?plain=1#L50)) |

## T1448's arms again

These are the same PTX as T1448's except for two lines: the `probe_threads` word, and an unused register declaration.

**ptxas 13.3.73**

| arm | price read | `f4k` | `f8k` | `g` |
|---|---|---|---|---|
| E | over B | 1.0021 [1.0017, 1.0025] ([13.3.73/f4k:27](13.3.73/f4k/summary.md?plain=1#L27)) | 1.0012 [1.0008, 1.0016] ([13.3.73/f8k:27](13.3.73/f8k/summary.md?plain=1#L27)) | 1.0537 [1.0279, 1.0796] ([13.3.73/g:29](13.3.73/g/summary.md?plain=1#L29)) |
| G1 | over E | 1.0979 [1.0971, 1.0986] ([13.3.73/f4k:28](13.3.73/f4k/summary.md?plain=1#L28)) | 1.0964 [1.0957, 1.0971] ([13.3.73/f8k:28](13.3.73/f8k/summary.md?plain=1#L28)) | 1.3055 [1.2682, 1.3428] ([13.3.73/g:30](13.3.73/g/summary.md?plain=1#L30)) |
| G2 | over E | 1.2213 [1.2206, 1.2221] ([13.3.73/f4k:29](13.3.73/f4k/summary.md?plain=1#L29)) | 1.2141 [1.2133, 1.2149] ([13.3.73/f8k:29](13.3.73/f8k/summary.md?plain=1#L29)) | 1.8852 [1.8142, 1.9561] ([13.3.73/g:31](13.3.73/g/summary.md?plain=1#L31)) |
| G3 | over E | 1.2368 [1.2361, 1.2376] ([13.3.73/f4k:30](13.3.73/f4k/summary.md?plain=1#L30)) | 1.2494 [1.2486, 1.2502] ([13.3.73/f8k:30](13.3.73/f8k/summary.md?plain=1#L30)) | 2.0125 [1.9359, 2.0891] ([13.3.73/g:32](13.3.73/g/summary.md?plain=1#L32)) |
| EP | over E | 1.6100 [1.6041, 1.6159] ([13.3.73/f4k:31](13.3.73/f4k/summary.md?plain=1#L31)) | 1.9470 [1.9099, 1.9842] ([13.3.73/f8k:31](13.3.73/f8k/summary.md?plain=1#L31)) | 1.4457 [1.4001, 1.4914] ([13.3.73/g:33](13.3.73/g/summary.md?plain=1#L33)) |
| H5 | over B | 1.0093 [1.0088, 1.0097] ([13.3.73/f4k:32](13.3.73/f4k/summary.md?plain=1#L32)) | 1.0043 [1.0039, 1.0048] ([13.3.73/f8k:32](13.3.73/f8k/summary.md?plain=1#L32)) | 1.0697 [1.0419, 1.0975] ([13.3.73/g:34](13.3.73/g/summary.md?plain=1#L34)) |
| RA | over B | 0.9995 [0.9991, 1.0000] ([13.3.73/f4k:33](13.3.73/f4k/summary.md?plain=1#L33)) | 1.0003 [0.9996, 1.0009] ([13.3.73/f8k:33](13.3.73/f8k/summary.md?plain=1#L33)) | 1.0526 [1.0257, 1.0796] ([13.3.73/g:35](13.3.73/g/summary.md?plain=1#L35)) |
| H9 | over RA | — | — | 1.0527 [1.0186, 1.0869] ([13.3.73/g:36](13.3.73/g/summary.md?plain=1#L36)) |
| ALL | over B | 1.1162 [1.1156, 1.1167] ([13.3.73/f4k:34](13.3.73/f4k/summary.md?plain=1#L34)) | 1.1053 [1.1048, 1.1058] ([13.3.73/f8k:34](13.3.73/f8k/summary.md?plain=1#L34)) | 1.3364 [1.3036, 1.3692] ([13.3.73/g:37](13.3.73/g/summary.md?plain=1#L37)) |

**ptxas 12.9.86**

| arm | price read | `f4k` | `f8k` | `g` |
|---|---|---|---|---|
| E | over B | 1.0019 [1.0015, 1.0022] ([12.9.86/f4k:27](12.9.86/f4k/summary.md?plain=1#L27)) | 1.0019 [1.0015, 1.0022] ([12.9.86/f8k:27](12.9.86/f8k/summary.md?plain=1#L27)) | 1.0051 [0.9983, 1.0118] ([12.9.86/g:29](12.9.86/g/summary.md?plain=1#L29)) |
| G1 | over E | 1.1030 [1.1023, 1.1038] ([12.9.86/f4k:28](12.9.86/f4k/summary.md?plain=1#L28)) | 1.0962 [1.0956, 1.0968] ([12.9.86/f8k:28](12.9.86/f8k/summary.md?plain=1#L28)) | 1.3787 [1.3616, 1.3959] ([12.9.86/g:30](12.9.86/g/summary.md?plain=1#L30)) |
| G2 | over E | 1.2268 [1.2259, 1.2277] ([12.9.86/f4k:29](12.9.86/f4k/summary.md?plain=1#L29)) | 1.2173 [1.2165, 1.2182] ([12.9.86/f8k:29](12.9.86/f8k/summary.md?plain=1#L29)) | 1.6550 [1.6363, 1.6736] ([12.9.86/g:31](12.9.86/g/summary.md?plain=1#L31)) |
| G3 | over E | 1.2210 [1.2203, 1.2218] ([12.9.86/f4k:30](12.9.86/f4k/summary.md?plain=1#L30)) | 1.2254 [1.2245, 1.2262] ([12.9.86/f8k:30](12.9.86/f8k/summary.md?plain=1#L30)) | 1.7258 [1.7076, 1.7439] ([12.9.86/g:32](12.9.86/g/summary.md?plain=1#L32)) |
| EP | over E | 3.1686 [3.1249, 3.2124] ([12.9.86/f4k:31](12.9.86/f4k/summary.md?plain=1#L31)) | 2.6475 [2.5644, 2.7306] ([12.9.86/f8k:31](12.9.86/f8k/summary.md?plain=1#L31)) | 1.6152 [1.5969, 1.6335] ([12.9.86/g:33](12.9.86/g/summary.md?plain=1#L33)) |
| H5 | over B | 1.0108 [1.0104, 1.0112] ([12.9.86/f4k:32](12.9.86/f4k/summary.md?plain=1#L32)) | 1.0061 [1.0057, 1.0065] ([12.9.86/f8k:32](12.9.86/f8k/summary.md?plain=1#L32)) | 1.0072 [0.9998, 1.0146] ([12.9.86/g:34](12.9.86/g/summary.md?plain=1#L34)) |
| RA | over B | 0.9985 [0.9981, 0.9990] ([12.9.86/f4k:33](12.9.86/f4k/summary.md?plain=1#L33)) | 1.0018 [1.0014, 1.0021] ([12.9.86/f8k:33](12.9.86/f8k/summary.md?plain=1#L33)) | 1.0001 [0.9927, 1.0074] ([12.9.86/g:35](12.9.86/g/summary.md?plain=1#L35)) |
| H9 | over RA | — | — | 0.9964 [0.9870, 1.0058] ([12.9.86/g:36](12.9.86/g/summary.md?plain=1#L36)) |
| ALL | over B | 1.1201 [1.1196, 1.1207] ([12.9.86/f4k:34](12.9.86/f4k/summary.md?plain=1#L34)) | 1.1057 [1.1053, 1.1061] ([12.9.86/f8k:34](12.9.86/f8k/summary.md?plain=1#L34)) | 1.3743 [1.3589, 1.3898] ([12.9.86/g:37](12.9.86/g/summary.md?plain=1#L37)) |

**At fa4's shape, every one of T1448's arms but EP is within the predicted band** (±0.5% of T1448's reading where that was within 2% of 1, ±2% elsewhere): E, G1, G2, G3, H5, RA, ALL, R and CAL.
- EP, a 1,500-cycle spin at the relay's place, replicated in 13.3.73's `f4k`, the bench with no other process: ×1.610 against T1448's 1.592.
- It did not replicate in the other three fa4 cells: ×1.947 against T1448's 1.693 (13.3.73 `f8k`), ×3.169 against 1.597 and ×2.648 against 1.696 (12.9.86 `f4k`, `f8k`).
- At the GEMM's shape, G2 and G3 under both ptxas and 13.3.73's EP have intervals wholly outside the band; the rest overlap it or are read against broken controls.

## Against the predictions (stated before the run, in the test's README)

Each toolchain is read by its own rows. The GEMM's are read only where they are far from 1, since its controls failed.

- **Met:**
  - G6's excess over E at most half of G4's (the condition, G4 above 1.01, held in every cell): at fa4's shape 0.0034 against 0.0236 and below 0 against 0.0233 (13.3.73), 0.0010 against 0.0333 and 0.0002 against 0.0309 (12.9.86). At the GEMM's shape 0.05 against 0.28 and 0.013 against 0.26, though uncalibrated there.
  - The checks: every arm `ok=1` before and after timing in every bench, with the added warp's responses and FULL waits counted.
  - `threads=544` and `416`, `regs` 54–62, `local_bytes=0` in EW, G4, G5 and G6.
  - Every audit PASS; `t516_shape=0` in every build.
  - G6's fence is one `MEMBAR.ALL.GPU` a pair, and its relaxed arrives are bare `SYNCS.ARRIVE`s (below).
  - T1448's arms at fa4's shape, EP apart (above); at the GEMM's, ALL under both ptxas (1.3364 against 1.3542, 1.3743 against 1.3531) and 12.9.86's RA (1.0001 against 0.9990), though on broken controls.
  - The register check under 13.3.73: 0 spill bytes as captured and at 184, some at 176 (8 bytes stored, 4 loaded). These plans turned out infeasible (below), so this means nothing.
  - **Part 2**, all met on both builds: `holder_beside` = `holders`, `pair_hold_timeouts=0`, `sm_mismatch=0`, `live_left=0`, and 51,256–52,255 launches a row against T1448's 60. `d_mmah` fired (`holder_foreign>0`, `overlaps>0`) and `d_hsh` read 0, calibrated: d_mmah's rate per pair p = `overlaps`/`pairs` = 1, so (1 − p)^n = 0 < 0.01.
- **Failed:**
  - **G4 over E ≤ 1.005 in every bench (HW-G1 on the relay warp, the main prediction):** 1.0233–1.0333 at fa4's shape and 1.26–1.28 at the GEMM's. The prediction rested on T746's reading that a fence costs what its own warp has in flight, and the relay warp has nothing else in flight. The fence still costs more than a stage can hide at both shapes. The README's alternative (the fence costing what the SM has in flight) expected G4 near E where the fence fits under a stage, fa4's case by its estimate, and above it at the GEMM's; at fa4's shape G4 was above 1% anyway, so that alternative held only at the GEMM's. Its other half, that G6 would show whether one fence for two fills brings the price back there, is undecided at the GEMM's shape (×1.051, ×1.013 on uncalibrated benches); at fa4's shape it does bring it back.
  - G4 over EW within 0.997–1.005: 1.022–1.036 at fa4's shape, 1.26–1.28 at the GEMM's.
  - G4 over G1 the inverse of G1 over E within 1%: 0.932–0.941 at fa4's shape against about 0.91; at the GEMM's 1.03 (13.3.73) and 0.93 (12.9.86) against about 0.77 and 0.73.
  - **G5 over B ≤ 1.005 and within 0.5% of G4 over B:** 1.0563–1.0823 at fa4's shape, 1.63–1.81 at the GEMM's.
  - G5 over G1 the inverse of G1 over B within 1%: 0.962–0.981 at fa4's shape against about 0.91; at the GEMM's 1.47 (13.3.73) and 1.20 (12.9.86) against about 0.77 and 0.72.
  - EW over E within 0.997–1.005 in every bench, under 13.3.73 only and narrowly: its `f8k` reads 0.9969 [0.9958, 0.9979], just below the range and free by the 1% rule (its `f4k` 1.0015). Under 12.9.86 the fa4 cells meet it (0.9975, 0.9984); the GEMM cells are undecided.
  - The register check under 12.9.86: no spill at 176, against "more likely than not some" (meaningless, as above).
  - T1448's arms: EP in three fa4 cells; at the GEMM's shape G2 and G3 under both ptxas and 13.3.73's EP.
  - The controls at the GEMM's shape, under both ptxas: R within ±0.3% (1.0371, 1.0097) and CAL at 1.008–1.012 (1.0805, 1.0332).
- **Conditions that did not arise:** G6 over E ≤ 1.005 and G6 over G4 within 0.995–1.005 were predicted "if G4 is free"; G4 was not. G6 over E reads 0.9989–1.0034 at fa4's shape anyway.
- **Undecided** (the GEMM benches' controls failed): EW over E (×1.078 and ×1.004); G6 over E at 1% (×1.051 and ×1.013); the GEMM's other T1448 arms (G1, 12.9.86's EP, E, 13.3.73's RA, H5, H9) against their bands.

## The register plan: regcheck and HWCTA5

`regcheck.txt` (per toolchain) assembled the captured kernel (`6712093b2`) three ways: as captured, and at `.reqntid 544`, `.maxnreg 120` with the softmax's `setmaxnreg.inc` at 184 or at 176. In those last two only the limits change; the added warp's code is not there.

| ptxas | as captured | inc 184 | inc 176 |
|---|---|---|---|
| 13.3.73 | 128 registers at entry, 0 spill | 96 at entry, 0 spill | 96 at entry, 8 bytes spill stores, 4 loads |
| 12.9.86 | 128 at entry, 0 spill | 96 at entry, 0 spill | 96 at entry, 0 spill |

([13.3.73/regcheck.txt](13.3.73/regcheck.txt), [12.9.86/regcheck.txt](12.9.86/regcheck.txt).)

**Both builds give 96 registers at entry with a 17th warp, not 120.** HWCTA5 reads this as ptxas sizing a `setmaxnreg` kernel's entry count for whole warpgroups: 5 × 128 × 96 ≤ 65,536 < 5 × 128 × 104. That is an inference from the arithmetic; no documentation states it.
- At 96 the plan can only release 4 × 48 + 4 × 16 = 256 registers a lane for the softmax's `.inc`. 176 and 184 need 640 and 704 (S:46441–46451), so the `.inc` in both plans assembled here would never return.
- The test's README took 176 or 184 as the softmax's ceiling. It is 128: the added warp costs fa4's softmax 64 registers.
- This test cannot price that. whole-kernel W and G4 arms, at `.maxnreg 96` and softmax 128, are built to (not yet run).
- For the GEMM, the probe's 416 threads at `.maxnreg 152` need no `setmaxnreg`. Whether TxVerify's GEMM uses it, and so whether its entry count is sized for four warpgroups (128 registers), is not known here.

## SASS (each build's `.audit`, both builds)

- **Fences per arm:**
  - **G4 and G5:** `MEMBAR.ALL.GPU` +6 over B at fa4's shape and +1 at the GEMM's, one per relay site.
  - **G6:** +3 and +1, one per pair (the audit's cap).
  - **EW:** exactly B's, so its default remote arrives emit no fence.
- **Every relay fence is on the added warp's own path:** from no new `MEMBAR.ALL.GPU` is a copy or an MMA reachable (the audit's path check).
- **G6's `fence.acq_rel.cluster`** lowers to a `.release.cluster` arrive's fence (`MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR`) followed by an unguarded `CCTL.IVALL` waiting on every scoreboard (mask 0x3f). For example, 13.3.73's `g_G6` at 0x25b0–0x25f0, then `SYNCS.ARRIVE.TRANS64.RED.A1T0` at 0x2600.
  - Its `mbarrier.arrive.relaxed.cluster` arrives are that bare remote `SYNCS.ARRIVE…RED`, with nothing before them.
  - That is why G6's `CCTL.IVALL` count is G4's plus one per pair: 23 against 20 at fa4's shape, 7 against 6 at the GEMM's.
- **`t516_shape=0` in all 54 builds.** The GEMM's one-lane `.acquire.cluster` EMPTY waits are `@P CCTL.IVALL` waiting on a scoreboard, as in T1448.
- **H9 against RA** (`h9-delta.txt`) changes only the producer prologue's address arithmetic and padding, as in T1448.

## Part 2: the holder rows with the carveout

The holder rows are [`../../tests/cta2-pair/`](../../tests/cta2-pair/README.md)'s `d_hsh` and `d_mmah`, T1448's rows with `CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT` = 100 on both kernels, `probe` and `holder`. Their PTX is T1448's; each `holders` line prints `carveout=100`. Each row ran 30 s per toolchain; the cells are the rows' final `total` lines.

| ptxas | row | launches | pairs | holders | `holder_beside` | `holder_foreign` | `overlaps` | `pair_hold_timeouts` | `sm_mismatch` | evidence |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 13.3.73 | `d_hsh` | 52,049 | 3,851,626 | 7,703,252 | 7,703,252 | 0 | 0 | 0 | 0 | [13.3.73 d_hsh:9–10](cta2-pair/13.3.73/cta2-pair-d_hsh.out#L9-L10) |
| 13.3.73 | `d_mmah` | 52,255 | 3,866,870 | 7,733,740 | 7,733,740 | 183,303,461,376 | 3,866,870 | 0 | 0 | [13.3.73 d_mmah:9–10](cta2-pair/13.3.73/cta2-pair-d_mmah.out#L9-L10) |
| 12.9.86 | `d_hsh` | 51,431 | 3,805,894 | 7,611,788 | 7,611,788 | 0 | 0 | 0 | 0 | [12.9.86 d_hsh:9–10](cta2-pair/12.9.86/cta2-pair-d_hsh.out#L9-L10) |
| 12.9.86 | `d_mmah` | 51,256 | 3,792,944 | 7,585,888 | 7,585,888 | 179,405,857,280 | 3,792,944 | 0 | 0 | [12.9.86 d_mmah:9–10](cta2-pair/12.9.86/cta2-pair-d_mmah.out#L9-L10) |

In every row: `live_left=0`, `holder_timeouts=0`, `undone=0`, `same_sm=0`, `foreign_rank0` and `foreign_rank1` 0, and `row_exit=0`. Both kernels capped at 168 registers fit a pair CTA and a holder per SM.

- **The carveout was the cause.** T1448's holder rows had `holder_beside=0` and timed out every hold, with T1448's harness and PTX. The only change is the carveout, and every holder was granted beside a live pair CTA.
- **`d_mmah`, the witness.** The follower deallocates at once, while the leader's 64 paired MMAs still write both CTAs' columns 0–127. In every pair, a holder on the follower's SM was granted its columns and saw the leader's MMA output: `overlaps` = `pairs`, 1.79e11–1.83e11 foreign words.
  - No launch faulted.
  - This is the hazard PTX's "must synchronize Tensor Memory accesses before attempting to collectively deallocate" guards (S:41456–41462), its first witness in these records.
- **`d_hsh`, FA4's handshake.** The follower waits on its own HS until the leader's last MMA has completed. 0 foreign words and 0 overlaps in 3.81M–3.85M pairs per build.
  - `d_mmah`'s rate is 1 per pair in the same geometry, so this zero is calibrated: FA4's dealloc handshake (default `.release.cta` remote arrives, default waits) keeps the leader's paired MMAs out of the follower's freed columns as compiled.
  - `early_ret_after_late_issue` = `pairs` there: each follower's dealloc returned only after the leader issued its own, as the handshake orders.
