# T1445 (`hwprice4` E-reacquire price on `fa4-clc-causal`, B300): on `large`, in cells tagged `inc.` for a clock-event reason, H and W are about 5% cheaper than E and T is slower

**Run.** One B300 run on November 24, 2026, with `sm_103a`, ptxas 13.3 (`tool-01`, V13.3.73) and 12.9 (`tool-02`, V12.9.86), seven built arms (`B`, `E`, `H`, `W`, `T`, `X`, `XF`) plus the A/A control label `R`, three shapes (`large`, `lpt`, `release`), and 128 rounds per arm and shape. The test source is `hardware/tests/hwprice4/` at `c2a49318a`; the cleaned run log is `hwprice4.out`.

**Status tags.** `ptxas` marks static lowering facts, not a hardware semantic verdict. `inc.` marks the `large` and `lpt` price cells because their samples include clock-event reason `0x0000000000000004`; `release` has no clock-event reason. The output checks are correctness checks for these inputs, not `HW0` evidence for the model's ordering claims.

## Acceptance

- **Preflight — met.** The run prepared all seven arms from the stored text and confirmed the text identity (`hwprice4.out:2`); ptxas 13.3 and 12.9 built all seven arms and the host runner built (`hwprice4.out:3-5`).
- **Timing status — met.** All six tool/shape cells returned `ok` (`hwprice4.out:6-11`; the per-cell `timing.status` files are also filed).
- **Reference and identity checks — met.** In every cell, B's sampled reference passed with zero tolerance failures and zero NaN words, and every arm matched B before and after timing (`run/summary.md:19,34,49,75,90,105`; direct checks are filed under each tool and shape).
- **Clock-event reason — partly met.** `release` had none (`run/summary.md:50,106`); `large` and `lpt` reported `0x0000000000000004` under both toolchains (`run/summary.md:20,35,76,91`), so those four price cells are `inc.` for this acceptance item.
- **A/A control — met.** Every R row's 95% interval is within `[0.99, 1.01]` (`run/summary.md:25,40,55,81,96,111`).
- **E resolution — met.** Every E row's mean interval resolves to at most +/-0.5% (`run/summary.md:24,39,54,80,95,110`, whose `resolves 1%` field is `True`).
- **Price reading — met.** The tables below report each arm over B, over the A/A control R, and over E where the run produced it. An over-E interval wholly below `1` is cheaper than E; the run's 42 95% intervals mean about two marginal misses are possible by chance (`hardware/tests/hwprice4/README.md:51,70`).

## Prices

The interval in each cell is the run's 95% mean interval. `B` is arm/B, `R` is arm/R (the A/A-net price), and `E` is arm/E. `R` has no over-R or over-E row.

### ptxas 13.3

#### `large` — `inc.`

Evidence: `run/summary.md:17-30`.

| Arm | Over B | Over R | Over E |
|---|---|---|---|
| E | 1.0532 [1.0524, 1.0540] | 1.0526 [1.0515, 1.0537] | — |
| R | 1.0006 [0.9998, 1.0014] | — | — |
| H | 1.0007 [1.0001, 1.0013] | 1.0001 [0.9992, 1.0011] | 0.9502 [0.9492, 0.9511] |
| W | 1.0051 [1.0043, 1.0059] | 1.0045 [1.0034, 1.0057] | 0.9543 [0.9535, 0.9552] |
| T | 1.0720 [1.0712, 1.0728] | 1.0714 [1.0703, 1.0725] | 1.0179 [1.0169, 1.0189] |
| X | 1.0527 [1.0520, 1.0534] | 1.0521 [1.0511, 1.0531] | 0.9995 [0.9985, 1.0005] |
| XF | 1.0537 [1.0531, 1.0544] | 1.0531 [1.0520, 1.0543] | 1.0005 [0.9996, 1.0014] |

#### `lpt` — `inc.`

Evidence: `run/summary.md:32-45`.

| Arm | Over B | Over R | Over E |
|---|---|---|---|
| E | 0.9999 [0.9993, 1.0006] | 0.9997 [0.9988, 1.0006] | — |
| R | 1.0003 [0.9996, 1.0009] | — | — |
| H | 1.0014 [1.0008, 1.0021] | 1.0011 [1.0002, 1.0021] | 1.0015 [1.0005, 1.0025] |
| W | 1.0010 [1.0004, 1.0016] | 1.0008 [0.9999, 1.0016] | 1.0011 [1.0002, 1.0020] |
| T | 1.0051 [1.0043, 1.0059] | 1.0048 [1.0039, 1.0058] | 1.0052 [1.0042, 1.0062] |
| X | 0.9997 [0.9989, 1.0005] | 0.9994 [0.9984, 1.0004] | 0.9998 [0.9987, 1.0008] |
| XF | 0.9997 [0.9991, 1.0003] | 0.9994 [0.9985, 1.0003] | 0.9998 [0.9989, 1.0006] |

#### `release`

Evidence: `run/summary.md:47-60`.

| Arm | Over B | Over R | Over E |
|---|---|---|---|
| E | 1.0068 [1.0066, 1.0070] | 1.0068 [1.0066, 1.0070] | — |
| R | 1.0000 [0.9999, 1.0002] | — | — |
| H | 0.9986 [0.9984, 0.9987] | 0.9985 [0.9983, 0.9987] | 0.9918 [0.9915, 0.9921] |
| W | 1.0007 [1.0006, 1.0009] | 1.0007 [1.0005, 1.0010] | 0.9940 [0.9937, 0.9942] |
| T | 1.0151 [1.0150, 1.0153] | 1.0151 [1.0149, 1.0153] | 1.0082 [1.0080, 1.0085] |
| X | 1.0068 [1.0066, 1.0069] | 1.0068 [1.0066, 1.0070] | 1.0000 [0.9997, 1.0002] |
| XF | 1.0041 [1.0039, 1.0042] | 1.0040 [1.0038, 1.0042] | 0.9972 [0.9970, 0.9975] |

### ptxas 12.9

#### `large` — `inc.`

Evidence: `run/summary.md:73-86`.

| Arm | Over B | Over R | Over E |
|---|---|---|---|
| E | 1.0538 [1.0529, 1.0548] | 1.0538 [1.0526, 1.0549] | — |
| R | 1.0001 [0.9993, 1.0008] | — | — |
| H | 1.0011 [1.0004, 1.0019] | 1.0011 [1.0001, 1.0021] | 0.9500 [0.9489, 0.9512] |
| W | 1.0069 [1.0060, 1.0077] | 1.0068 [1.0057, 1.0080] | 0.9555 [0.9544, 0.9566] |
| T | 1.0710 [1.0702, 1.0718] | 1.0709 [1.0699, 1.0720] | 1.0163 [1.0152, 1.0174] |
| X | 1.0535 [1.0528, 1.0543] | 1.0535 [1.0524, 1.0546] | 0.9997 [0.9985, 1.0009] |
| XF | 1.0539 [1.0533, 1.0546] | 1.0538 [1.0528, 1.0549] | 1.0001 [0.9990, 1.0012] |

#### `lpt` — `inc.`

Evidence: `run/summary.md:88-101`.

| Arm | Over B | Over R | Over E |
|---|---|---|---|
| E | 1.0023 [1.0015, 1.0030] | 1.0015 [1.0004, 1.0025] | — |
| R | 1.0008 [1.0001, 1.0015] | — | — |
| H | 1.0006 [1.0000, 1.0013] | 0.9998 [0.9989, 1.0007] | 0.9984 [0.9974, 0.9994] |
| W | 1.0014 [1.0007, 1.0021] | 1.0006 [0.9996, 1.0016] | 0.9992 [0.9982, 1.0001] |
| T | 1.0076 [1.0069, 1.0083] | 1.0068 [1.0058, 1.0078] | 1.0054 [1.0043, 1.0064] |
| X | 1.0019 [1.0012, 1.0026] | 1.0011 [1.0001, 1.0020] | 0.9996 [0.9986, 1.0007] |
| XF | 1.0031 [1.0024, 1.0037] | 1.0022 [1.0013, 1.0032] | 1.0008 [0.9997, 1.0019] |

#### `release`

Evidence: `run/summary.md:103-116`.

| Arm | Over B | Over R | Over E |
|---|---|---|---|
| E | 1.0100 [1.0099, 1.0102] | 1.0100 [1.0098, 1.0102] | — |
| R | 1.0001 [0.9999, 1.0002] | — | — |
| H | 1.0015 [1.0013, 1.0017] | 1.0014 [1.0012, 1.0016] | 0.9915 [0.9913, 0.9918] |
| W | 1.0003 [1.0001, 1.0005] | 1.0002 [1.0000, 1.0005] | 0.9904 [0.9901, 0.9906] |
| T | 1.0183 [1.0182, 1.0185] | 1.0183 [1.0180, 1.0185] | 1.0082 [1.0080, 1.0084] |
| X | 1.0103 [1.0101, 1.0104] | 1.0102 [1.0100, 1.0104] | 1.0002 [1.0001, 1.0004] |
| XF | 1.0094 [1.0093, 1.0096] | 1.0094 [1.0091, 1.0096] | 0.9994 [0.9992, 0.9996] |

## Static SASS at the six sites

The six PTX sites are lines 528, 565, 603, 640, 689 and 734 (`run/inputs.json:3-56`). The filed `sites-<arm>.txt` windows are the direct SASS evidence for each toolchain and arm; the aggregate counts and opcode deltas are in `run/summary.md:8-15,64-71`.

- **13.3 (`ptxas`).** B has 4,656 instructions, 128 registers, no spills, 901 uniform-datapath instructions and 163 `R2UR`. E has 5,120 instructions, 128 registers, no spills, 871 uniform instructions and 158 `R2UR`; all six E waits lower to `SYNCS.PHASECHK.TRANS64.TRYWAIT` with a predicated branch, and the arm adds `FENCE.VIEW.ASYNC.S` and `MEMBAR.ALL.CTA` in its static delta. H and W each have 4,688 instructions, unchanged registers/spills/uniform/R2UR counts, no fence-like opcode, and the same six-site `TRYWAIT` plus branch lowering.
- **12.9 (`ptxas`).** B has 4,888 instructions, 128 registers, no spills, 1,037 uniform-datapath instructions and 147 `R2UR`. E has 5,344 instructions, 128 registers, no spills, 990 uniform instructions and 148 `R2UR`; its six waits lower to `SYNCS.PHASECHK.TRANS64.TRYWAIT` plus predicated branch, with no fence-like opcode in the aggregate delta. H and W each have 4,912 instructions, unchanged registers/spills/uniform/R2UR counts, no fence-like opcode, and the same six-site `TRYWAIT` plus branch lowering.
- **Placement shown by the windows.** E's check is in the elected lane immediately before the refill's transaction-count arrive; H's is in every load-warp lane before that site's EMPTY wait; W's is in every load-warp lane immediately after the EMPTY wait. The six windows for E/H/W under both toolchains are filed at `run/tool-01/sites-{E,H,W}.txt` and `run/tool-02/sites-{E,H,W}.txt`.

## What it separates

- It measures E's whole-kernel price on `fa4-clc-causal` against both a no-E B build and the module-switch A/A control R, across `large`, `lpt` and `release`, under both ptxas releases (`run/summary.md:24-60,80-116`).
- It separates two warp-wide placements (H and W) and the `test_wait` form (T) from E on this launch. H and W are about 5% cheaper than E on `large` under both toolchains; T is about 1.6–1.8% slower than E there. On `lpt` the alternatives are within about 0.5% except T, and on `release` W is about 0.6–1.0% cheaper while T is about 0.8% slower (`run/summary.md:26-30,41-45,54-60,82-86,97-101,112-116`).
- It distinguishes ptxas's static lowering: 13.3 adds fence-like opcodes to E while 12.9 does not, and H/W retain the baseline resource counts (`run/summary.md:10-12,66-68`).
- It checks the deterministic output/reference contract for the sampled rows and records whether clock-event reasons were present (`run/summary.md:19-20,34-35,49-50,75-76,90-91,105-106`).

## What it does not separate

- It is one B300 run and one driver, with cubins only; it does not establish behavior on another GPU, driver, JIT path, ptxas release, or repeated-run stability. The four `inc.` cells do not meet the no-clock-event acceptance because the samples recorded reason `0x0000000000000004` (`run/summary.md:20,35,76,91`).
- It does not prove the model's general safety or ordering claim for E, H or W. The passing reference and bitwise identity checks cover these deterministic inputs and sampled rows, not all legal inputs or executions (`run/summary.md:19,34,49,75,90,105`).
- The `release` graph contains short launches whose inter-launch gaps dilute the kernel ratio toward `1`; `large` and `lpt` are the throughput shapes (`hardware/tests/hwprice4/README.md:51`).
- X and XF are diagnostic forms only: the model refuses the relaxed wait by name, so their prices do not make them legal candidates. The run measures them as controls, not as proposed edits (`hardware/tests/hwprice4/README.md:33,70`).
- The run does not isolate the cost of each individual site or attribute the measured time to hardware rather than compiled-code placement; the SASS files show what ptxas emitted, and the timing is for the complete launch (`run/tool-01/sites-E.txt`, `run/tool-02/sites-E.txt`, `run/summary.md:10-15,66-71`).

## Files and hashes

The cleaned log replaces only its path-bearing first line with `Results: <run directory>`; the remaining log lines are the run output. `run/summary.md` and `run/inputs.json` are byte-for-byte copies of the corresponding run artifacts. The per-toolchain directories contain every arm's full SASS and six-site windows, plus each shape's checks, GPU samples and timing status. `sha256.txt` gives the SHA-256 of every filed file other than the manifest itself, including the four source files and this record.
