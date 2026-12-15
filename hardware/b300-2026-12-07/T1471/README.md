# T1471 (B300): a CTA barrier never left a store by a lane other than its warp's first unseen by another warp's load after it, for lanes 1, 17 and 31 as for lane 0; an unordered store stamped before the last warp's arrival was never missed either: HW0 cal., delay?

**Question.** PTX: the barrier "guarantees that when the barrier completes, prior memory accesses requested by this thread are performed relative to all threads participating in the barrier" ([S:26712–26716](../../../reference/ptx-isa-9.4.txt#L26712)), and "A bar{.cta}.sync or bar{.cta}.red or bar{.cta}.arrive operation synchronizes with a bar{.cta}.sync or bar{.cta}.red operation executed on the same barrier" ([S:7273–7274](../../../reference/ptx-isa-9.4.txt#L7273)). Both speak of every participating thread, so a store by any lane before `bar.sync 0` is seen by a load in another warp after it. draft rule D-WBAR counts one arrival per warp, at its first lane, and releases only that lane's earlier accesses. It therefore loses this order for a store by any other lane, the most common CTA-barrier publication (K:c47-ampere-streamk:2203–2212: every lane's `st.shared`, `bar.sync 0`, then `ld.shared.v4` of words other lanes stored). The suite had no file of it: `collectives/named-barrier-publishes-store` stores from lane 0. Does the B300 ever show the stale load for a storing lane k = 1, 17 or 31, with k = 0 as a control?

**Program** (`hardware/tests/bar-lane-publish/probe.ptx.in`, `run.sh`). 128 threads (four warps) per CTA, 296 CTAs, 8,192 trials per CTA per launch, 64 launches per row. The storing lane is k = 0, 1, 17 or 31 by CTA index mod 4, so every row covers all four lanes with the same code, only the store's predicate differing; each lane has 38,797,312 trials per row (155,189,248 per row). Each trial writes a fresh value v (a per-CTA epoch carried across launches times the trial count, plus the trial index, plus 1). The shared word is zeroed at each launch; the global word persists across launches through the epoch. Within a trial:
- warp 0 spins 2,000 cycles (`%clock64`), so the other warps already wait at the barrier and warp 0 arrives last; its lane k then stores v to DATA (a plain `st.global` or `st.shared`), and the warp meets the barrier;
- warp 1 goes straight to the barrier; after it, its lane 0 loads DATA with a plain `ld` and counts a stale value (below v), a fresh one (equal) or a newer one (above; 0 in every row);
- warps 2 and 3 only meet the barrier.

Every thread of the CTA reaches one barrier instruction per trial in the `bar` and `barrier` forms, as `.aligned` requires (S:26734–26737). Rows (`<form>_<space>_<row>`, space `global` or `shared`):
- `bar_q`: the question, `bar.sync 0`.
- `bar_qf`: the question behind a backlog: before lane k's store all of warp 0 issues 16 `st.volatile` stores, each lane to its own 128-byte line (in shared memory one bank per instruction, a 32-way conflict).
- `barrier_q`: `barrier.sync 0` at the one site. Its loop is `bar_q`'s machine code for global memory and differs only in scheduling for shared memory (below), so it tests the spelling, not another hardware path.
- `split_q`: `barrier.sync 0` with lane k at its own site: lane k branches away from its warp-mates, stores, and runs its own `barrier.sync 0` (the non-aligned form lets a warp's lanes arrive at different sites, S:26702–26707).
- `named_q`: a named barrier joined by warps 0 and 1 only (`bar.sync 1, 64`). Each trial starts with `bar.sync 0` by all four warps, and warps 0 and 2 both spin 2,000 cycles from it.
- Calibrations: `late` (lane k's store moved after the barrier: a store issued at the barrier's completion); `lateg0`, `lateg16`, `lateg64` (`late`, with the reader's load placed behind a shared gate load after the barrier and 0, 16 or 64 dependent `mad` steps feeding its address: a delay starting at completion, since instructions after `BAR.SYNC.DEFER_BLOCKING` that touch no memory may run before completion, T987); `early` (the reader's load moved above its barrier); `split_late` (the split form's store after lane k's own barrier); `named_np` (as `named_q`, but warp 2's lane k, outside the barrier, stores instead of warp 0's, so nothing orders the store before the load; warp 2 spins the same 2,000 cycles from the same `bar.sync 0` as warp 0, so its store issues near warp 0's arrival).
- Stamped calibrations: `named_nps` and `named_npn` (`named_np` with clock stamps). Warps 0 and 2 read the clock (`%clock64`, low 32 bits) after their spin: warp 2 just before lane k's store, warp 0 just before its barrier. The stamps reach the reader through two shared words, written by warp 2's lane k after its store and by warp 0's lane 0 after the barrier, and read after the next trial's `bar.sync 0`, and the reader classifies each trial by d, warp 0's stamp minus warp 2's, in cycles. `nps` counts stale reads and trials with d ≥ 0 (the store stamped at or before warp 0's barrier stamp) and with d ≥ 16; `npn` counts stale reads and trials with d ≥ 0 and the stale reads with d < 0, the classifier's positive control.

Each toolchain ran every row: ptxas 13.3 (V13.3.73), ptxas 12.9 (V12.9.86) and the driver JIT (driver 615.71.10), all for `sm_103a`.

**Result.** Stale loads per row, summed over the four storing lanes (155,189,248 trials per cell); per-lane counts (k = 0 / 1 / 17 / 31) where any is nonzero and they differ:

| row | ptxas 13.3 | ptxas 12.9 | driver JIT |
|---|---|---|---|
| `bar_global_q` | 0 | 0 | 0 |
| `bar_global_qf` | 0 | 0 | 0 |
| `bar_global_late` | 681,110 (181,169 / 167,410 / 183,688 / 148,843) | 616,988 (133,397 / 169,172 / 160,466 / 153,953) | 18,532,321 (4,535,072 / 4,171,997 / 4,906,578 / 4,918,674) |
| `bar_global_lateg0` | 0 | 0 | 0 |
| `bar_global_lateg16` | 0 | 0 | 0 |
| `bar_global_lateg64` | 0 | 0 | 0 |
| `bar_global_early` | 155,189,248 | 155,189,248 | 155,189,248 |
| `bar_shared_q` | 0 | 0 | 0 |
| `bar_shared_qf` | 0 | 0 | 0 |
| `bar_shared_late` | 20,631 (5,247 / 5,044 / 5,266 / 5,074) | 20,443 (5,055 / 5,079 / 5,401 / 4,908) | 444 (95 / 180 / 98 / 71) |
| `bar_shared_lateg0` | 3 (1 / 0 / 2 / 0) | 1 (0 / 0 / 1 / 0) | 6 (0 / 3 / 0 / 3) |
| `bar_shared_lateg16` | 0 | 0 | 1 (0 / 0 / 1 / 0) |
| `bar_shared_lateg64` | 0 | 0 | 0 |
| `bar_shared_early` | 155,189,248 | 155,189,248 | 155,189,248 |
| `barrier_global_q` | 0 | 0 | 0 |
| `barrier_shared_q` | 0 | 0 | 0 |
| `split_global_q` | 0 | 0 | 0 |
| `split_global_late` | 155,189,248 | 155,189,248 | 155,189,248 |
| `split_shared_q` | 0 | 0 | 0 |
| `split_shared_late` | 155,189,248 | 155,189,248 | 155,189,248 |
| `named_global_q` | 0 | 0 | 0 |
| `named_global_np` | 2,424,624 (653,378 / 593,463 / 611,565 / 566,218) | 3,547,925 (990,697 / 875,596 / 885,091 / 796,541) | 10,289,804 (2,672,499 / 2,636,243 / 2,542,267 / 2,438,795) |
| `named_shared_q` | 0 | 0 | 0 |
| `named_shared_np` | 31,376 (7,958 / 7,913 / 7,845 / 7,660) | 30,583 (7,544 / 7,770 / 7,499 / 7,770) | 628,460 (155,692 / 157,079 / 151,952 / 163,737) |

Every row exited 0, the stamped rows (below) included; in every row of this table every CTA's counts summed to its trials, and none read a newer value.

**SASS** (`sass-excerpts.txt`). Under ptxas 13.3 and 12.9 every row keeps its labelled order, with no `MEMBAR`, `CCTL` or fence in the trial loop (the helper also decoded the first design's control bits: its `BAR.SYNC` waited on no scoreboard; these builds were not decoded again):
- `bar_q`, `barrier_q`: `@P STG.E [data]` or `@P STS [data]` (lane k), then the loop's one `BAR.SYNC.DEFER_BLOCKING 0x0`, then the reader's `LDG.E`/`LDS`. The two forms' global loops are identical; in the shared loops ptxas moves one `LEA` of the reader's address above `barrier_q`'s `BAR.SYNC`, so its `LDS` issues 2 slots after the barrier where `bar_q`'s issues 6 (13.3 and 12.9; 3 and 5 under the JIT).
- `bar_qf`: 16 `STG.E.STRONG.SYS` (or `STS` at one bank) by all of warp 0, then lane k's store, then `BAR.SYNC`.
- `split_q`: lane k's store, then `BRA.DIV` to a path of `WARPSYNC.COLLECTIVE.ALL`, one `BAR.SYNC.DEFER_BLOCKING R10, R10`, `ENDCOLLECTIVE`. The warp-mates reach their own copy of that path from their own site (13.3 `split_global_q`: lane k's `BRA.DIV` to 0x650, the mates' to 0x710, each with its own `WARPSYNC.COLLECTIVE.ALL` and `BAR.SYNC`). This is a different machine path from the aligned form's.
- `named_q`/`named_np`: `BAR.SYNC 0x0` at the top of each trial; warp 0's (or warp 2's) `@P STG`/`STS` after the spin; warp 2 then branches past `BAR.SYNC.DEFER_BLOCKING 0x1, 0x40`, which warps 0 and 1 meet; the reader's load follows it.
- `named_nps`/`named_npn`: warp 2's lane k store follows its clock read (`S2UR` or `CS2R ... SR_CLOCKLO`) by 3 to 6 instructions, and warp 0's `BAR.SYNC 0x1, 0x40` follows its own clock read by 8 to 12, in every build; the stamp words are `STS` after the store and after the named barrier.
- `late`: `BAR.SYNC`, then lane k's store and the reader's load, both computed from registers set before the loop. `lateg<n>`: the reader's gate `LDS`, n dependent `IMAD`s, then its load. `early`: the reader's load before `BAR.SYNC`.
- Driver JIT (from the cubins the run loaded): the same orders in every row, with shared accesses through `[UR4]`. No `MEMBAR`, `CCTL` or fence appears in any of the 84 listings (28 rows × 3 toolchains).

**Calibration and its reach.** The storing lane made no difference to any question row (all 0), nor a consistent one to `late`: its four lanes' counts are of one size, lane 0's included, and which lane leads changes from cell to cell. One calibration has a consistent lane order: in `named_global_np` lane 0's unordered store was missed most often and lane 31's least, under all three toolchains (about 10% to 24% apart), an effect of the lane or of its placement (each lane on its own quarter of the CTAs) on a store no barrier orders, so it bears on no order; `named_shared_np` shows no such order. The calibrations show that the detector sees a missed store; the stamped ones indicate that the question's store was not issued late enough for its zero to test the barrier's order.
- `early` (the reader's load about 2,000 cycles before the store) and `split_late` (lane k's store after its own diverged barrier, which the warp runs after its mates' path) read stale in every trial. They show only that the detector sees an older value.
- `late`: a store issued at the barrier's completion was missed by a load issued then, in 616,988 to 18,532,321 of 155M trials for global memory and 444 to 20,631 for shared memory, in every cell. Delaying the reader closes this window: one shared gate load before its load (`lateg0`) left global 0 and shared 1 to 6 stale, 16 further dependent `mad`s left one (JIT shared), and 64 left none. A store issued at completion is seen by a load issued about one shared-load round trip later.
- `named_np` fired in every cell: the reader after `bar.sync 1, 64` missed warp 2's store in 2,424,624 to 10,289,804 of 155M trials for global memory and 30,583 to 628,460 for shared memory, while `named_q`, warp 0's lane k storing, read 0. Its stale counts exceed `late`'s in five of six cells, which suggests (an inference across two code shapes, not a measurement) that most of its missed stores were issued after warp 0's arrival rather than at it; so it alone cannot tell the barrier's order from its latency.
- The stamped rows indicate the same. Among trials whose unordered store was stamped at or before warp 0's barrier stamp, none read stale, in any cell, nor among those 16 or more cycles before; `npn`'s stale reads all had d < 0:

| cell | `nps`: stale / trials, d ≥ 0 | `nps`: stale / trials, d ≥ 16 | `npn`: stale / trials, d ≥ 0 | `npn`: stale / trials, d < 0 |
|---|---|---|---|---|
| ptxas 13.3, global | 0 / 136,863,154 | 0 / 10,405,318 | 0 / 68,108,874 | 4,074 / 87,080,374 |
| ptxas 13.3, shared | 0 / 139,081,500 | 0 / 3,635,625 | 0 / 140,418,196 | 1,323 / 14,771,052 |
| ptxas 12.9, global | 0 / 42,500,513 | 0 / 5,805,509 | 0 / 102,799,095 | 87 / 52,390,153 |
| ptxas 12.9, shared | 0 / 142,506,200 | 0 / 1,016,639 | 0 / 148,505,041 | 1,496 / 6,684,207 |
| driver JIT, global | 0 / 114,777,618 | 0 / 23,790 | 0 / 130,847,066 | 0 / 24,342,182 |
| driver JIT, shared | 0 / 115,699,989 | 0 / 27,612,904 | 0 / 79,657,254 | 10 / 75,531,994 |

  The positive control (`npn`'s stale reads with d < 0) comes from `npn` only: `nps` records no stale count for d < 0, and `npn` ran separately, with a different spread of d (12.9 global: 42.5M trials with d ≥ 0 in `nps`, 102.8M in `npn`). It fired in five of six cells; in the JIT global cell `npn` read no stale value at all, so that cell's stamped zeros have no control. The stamps changed the timing too: `npn` missed 0 to 4,074 stores per cell where `named_np` missed 30,583 to 10,289,804. So a store stamped before warp 0's barrier stamp was never missed even when no barrier orders it (`nps`, `npn`), as the ordered store of the questions never was: delay alone may explain the question's zero.
- The calibrations with a store outside the barrier exist only in the named shape: `bar.sync 0` and `barrier.sync 0` without a count include every warp of the CTA, so no warp can store outside them. The `bar_`, `barrier_` and `split_` questions share the named question's timing (warp 0 spins, its lane k stores, it arrives last).

**Design check.** A fresh helper checked the first design against the SASS before the full run. It found that the calibrations fired only because the store issued after the load. Its `early` row loaded about 2,000 cycles before the store, and its `late` shared store waited on an `S2R SR_CgaCtaId` that ptxas re-materialized after the barrier. It also found that the flood, two other warps' stores 300 cycles before warp 0's, drained before the store, and that `barrier.sync 0` at one site compiled to `bar.sync 0`'s code. The rows above replace that design: the store's address is computed before the loop, the backlog is in warp 0, and the gated, split and named rows were added. The first design's 2-launch smoke run (`late` shared 99.98% stale, from the re-materialized address) is not counted.

**Caveats.**

- All warps of a CTA share one SM, so only the SM-local path is tested (one L1, the SM's shared memory), and DATA is one word.
- B300 only, one GPU (GPU 6). It ran through the agent board as backfill (`bus run`, 2026-12-07 15:04–15:24, 15:25–15:30, and from 15:44 and 15:47 for the stamped rows, EST) beside another member's backfill jobs, at a median 100% utilization (`outputs/gpu.txt`); rows took about 20 s each, mostly start-up.
- The storing lane is chosen by CTA index, so each lane runs on its own quarter of the CTAs. In the question and `late` rows no lane's counts differ consistently from the others'; in `named_global_np` lane 0's are highest and lane 31's lowest under every toolchain, which the placement may cause as well as the lane.
- The plain loads and stores of the calibration rows race by design (S:7116–7119); those rows decide only the detector's window, never a question.
- The `qf` backlog shows that the zero holds with lane k's store behind 16 stores of its warp. It does not separate the barrier's wait from the reader's load queuing behind the same backlog.
- The driver JIT's SASS was audited after the run, from the cubins the run loaded.
- ptxas 12.9's whole run exited 127 after its last row, every row having exited 0 (`outputs/status.txt`). `run.sh` had been edited and restored while that run was in its loop, and bash read a fragment of it at the end (`line 43: -DGATE=-1: command not found`). Every row of every toolchain ran the same preprocessed PTX as ptxas 13.3's, compared byte for byte; the edit added the named rows, whose PTX is new, and left the other rows' PTX unchanged.
- The named rows ran in a second board run (`named.sh`), right after the full run, and `nps` and `npn` in a third and fourth (`nps.sh`, `npn.sh`), on the same GPU with the same three toolchains; `named_np` and the stamped rows are compared across runs.
- The stamps give program order, not issue cycles: d ≥ 0 puts warp 2's store before warp 0's barrier instruction only to within the few instructions between each clock read and what follows it (SASS above). The stamp words are plain shared accesses too: the reader's read of a trial's stamps after the next `bar.sync 0` and warp 2's write of that trial's own stamp, after its 2,000-cycle spin, are unordered, a harness race that could misclassify a trial but not change whether it read stale.

**Meaning.** The stale load after the barrier was never observed. That is the outcome D-WBAR admits for a store by a lane other than its warp's first. The zero held at 0 of 38,797,312 trials per lane per cell, for k = 1, 17 and 31 and for the lane-0 control, across:
- every form: `bar.sync 0`, `barrier.sync 0` at one site and at lane k's own diverged site, and `bar.sync 1, 64`;
- both spaces, with and without a backlog, under all three compilers.

But an unordered store stamped before the last warp's barrier stamp was never missed either (`nps`, `npn`), so the zero does not show the barrier's order beyond its latency. Status: HW0 cal., delay?, B only, one machine and three compilers.

PTX's text gives this order (S:26712–26716, S:7273–7274), so the litmus file rests on PTX; this record is not the basis of a departure, and it shows only that the B300 never contradicted the text, at a timing where delay alone keeps the order. The hardware drew no distinction between a warp's first lane and its others in any question row or `late` row; `named_global_np`'s lane order concerns an unordered store and bears on no order. A model keeping one arrival per warp, at its first lane (D-WBAR), loses an order that PTX grants. The cost is a forbidden outcome admitted in the most common CTA-barrier publication, a completeness miss, not unsoundness. Separating order from delay needs a store issued before its warp's arrival yet slow enough to be missed without the order; no row here produced one: an unordered store stamped before the last arrival was never missed, and the `qf` backlog had no unordered twin. Tested here: stores, one word, within one CTA, the barrier's next completion, plain weak accesses. Not tested: loads before the barrier, `bar.red`, `bar.arrive`, and cluster barriers.

**Litmus.** `litmus/collectives/bar-sync-0-lane-1-store-seen-by-other-warp.litmus` (`forbidden`, `program clean`: lane 1's store, one `bar.sync 0` with lane 0 and warp 1's lane 32, lane 32's load) and its race twin `bar-sync-0-lane-1-store-after-barrier-races.litmus` (`bad`: lane 1's store after the barrier; the `late` rows read it stale, HW+). Both are 33-thread reductions in which warp 0's lanes 2–31 return at entry, as `named-barrier-publishes-store` is: the whole-warp 64-thread form ended in a search gap in the reset runner. At 0958fef80 the runner ends both files in a search gap, and it does the same for `named-barrier-publishes-store` and the two-thread `bar-warp-sync-other-lane-store-seen`, so no runner verdict is reported.

**Files.** `outputs/run-13.3.txt`, `outputs/run-12.9.txt`, `outputs/run-jit.txt` (each row's result lines `[stale, fresh, newer, k]` per CTA per launch, with counts; `nps` and `npn`: `[s0, t0, s16, k | t16 << 5]`, the stale reads and trials with d ≥ 0 and with d ≥ 16, `npn` holding its stale reads with d < 0 in place of `s16`); `outputs/gpu.txt` (`nvidia-smi` at each run's start and utilization samples); `outputs/status.txt` (each toolchain's and board run's exit and seconds); `sass-excerpts.txt` (every row, every toolchain); `sha256.txt`. Raw outputs, with every row's PTX, cubin, SASS and output, are in `<hw-outputs>/t1471/` on our B300 node (`SHA256SUMS`). Rerun: `SASS_DIR=<dir> CUDA_HOME=/usr/local/cuda-13.3 PTXAS=/usr/local/cuda-13.3/bin/ptxas hardware/tests/bar-lane-publish/run.sh` (drop `PTXAS` for the driver JIT; `ROWS` selects rows by their `fname:rname:form:mode:flood:gate[:np[:stamp]]` specs).
