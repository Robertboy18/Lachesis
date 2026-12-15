# T1453 (tmem-inplace, B300): ptxas keeps the tested allocator operations in place, and the calibrated CTA-barrier run sees no early free

Does ptxas keep `tcgen05.alloc` and `relinquish_alloc_permit` before `bar.sync`, and `tcgen05.dealloc` after `bar.sync`, the cluster barrier or an acquiring mbarrier wait, without a `tcgen05` fence? On a B300, can a queued successor overwrite a holder's Tensor Memory while its readers are still loading, when the holder frees after `bar.sync`?

## Run

November 27, 2026, by us. The assembly passes targeted `sm_103a` at `-O3` with ptxas 12.9.86, 13.0.88, 13.1.115, 13.2.78 and 13.3.73 and cuobjdump 13.3.73. The runtime pass ran offline cubins from 12.9.86 and 13.3.73 on one NVIDIA B300 SXM6 AC (148 SMs, driver 13040). The first compile used HWDEALLOC1's original probe and checker (`b6b8fb6bf`). The second compile and runtime used [HWDEALLOC2's harness](../../tests/tmem-inplace/README.md) at `845e2bf6d`.

The node commands, from the uploaded test directories with their sibling `common/`, were:

```sh
cd "$HOME/hw-tmem-inplace-1127/tmem-inplace"
ASSEMBLE_ONLY=1 OUT="$HOME/hw-tmem-inplace-1127/out-asm" CUDA_HOME=/usr/local/cuda-13.3 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.0/bin/ptxas /usr/local/cuda-13.1/bin/ptxas /usr/local/cuda-13.2/bin/ptxas /usr/local/cuda-13.3/bin/ptxas" timeout 900 bash run.sh > "$HOME/hw-tmem-inplace-1127/asm.log" 2>&1
cd "$HOME/hw-tmem-inplace-1127b/tmem-inplace"
ASSEMBLE_ONLY=1 OUT="$HOME/hw-tmem-inplace-1127b/out-asm" CUDA_HOME=/usr/local/cuda-13.3 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.0/bin/ptxas /usr/local/cuda-13.1/bin/ptxas /usr/local/cuda-13.2/bin/ptxas /usr/local/cuda-13.3/bin/ptxas" timeout 900 bash run.sh > "$HOME/hw-tmem-inplace-1127b/asm.log" 2>&1
ROWS="runtime_dealloc runtime_dealloc_calibration" RUN_RUNTIME=1 OUT="$HOME/hw-tmem-inplace-1127b/out-run" CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=0 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas" timeout 900 bash run.sh > "$HOME/hw-tmem-inplace-1127b/run.log" 2>&1
ROWS="bar_dealloc bar_dealloc_crossed" RUN_RUNTIME=1 OUT="$HOME/hw-tmem-inplace-1127b/out-run2" CUDA_HOME=/usr/local/cuda-13.3 CUDA_VISIBLE_DEVICES=0 PTXAS_LIST="/usr/local/cuda-12.9/bin/ptxas /usr/local/cuda-13.3/bin/ptxas" timeout 900 bash run.sh > "$HOME/hw-tmem-inplace-1127b/run2.log" 2>&1
```

The first assembly pass returned 1 from the checker after producing all 100 listings. The corrected assembly pass returned 0. The first runtime command used the former row names and returned 2 (`ROWS matches no row`), with no launches. The second returned 0, using the defaults of 64 launches, one trip per CTA, 20,000 ns reader hold and 12,000 ns allocator-warp hold.

## Assembly rows

Every family below has a plain, fenced, split-block, barrier-loop and deliberately crossed row per toolchain. The workload rows add a Tensor Memory load and its wait (`_ld`) or a store and its wait (`_st`), each with and without the corresponding fence. The deallocation rows already have the readers' final load and wait.

| Family | Rows per toolchain | What the ordinary rows show at all five versions |
| --- | ---: | --- |
| `bar_alloc` | 9 (5 base + 4 workload) | The allocation lowering stays before `BAR.SYNC` 5. |
| `bar_relinquish` | 9 (5 + 4) | The permit release stays before `BAR.SYNC` 5. |
| `bar_dealloc` | 7 (5 + 2 store) | The free stays after `BAR.SYNC` 5. |
| `cluster_dealloc` | 7 (5 + 2 store) | The free stays after either launch-dependent arm, `UCGABAR_ARV` / `UCGABAR_WAIT` or `BAR.SYNC` 0. |
| `mbar_dealloc` | 7 (5 + 2 store) | The free stays after the successful wait, whose predicate comes from `SYNCS.PHASECHK`. The other role's guarded `SYNCS.ARRIVE` is recognized. |

The corrected compile reports `kept` in all 170 ordinary rows and `crossed` with a path witness in all 25 deliberately crossed rows. Every listing's `ldtm_wait=before` checks the load's scoreboard before the barrier's arrival. The 60 guarded-opcode comparisons (`.fencediff`, 12 per toolchain) find no additional fence, barrier or allocator opcode from the explicit `tcgen05` fences, including the workload pairs. Some instruction positions change. In particular `bar_relinquish_fenced` can move `UVIRTCOUNT.DEALLOC.SMPOOL` within the same side of the barrier. These rows establish compiled order for the listed shapes (CO). They leave store completion, other lowerings (including JIT and `cta_group::2`) and general hardware order open.

The first checker returned 12 kept, 5 crossed and 3 undecided per version. It missed the cluster dispatch's CTA arm, allowed inconsistent decisions on the same predicate and discarded guarded mbarrier arrives. The corrected checker keeps 95 of those 100 old listings. The remaining five are the unrolled `cluster_dealloc_loop`'s infeasible zero-trip path after testing a positive trip count. Recompiling with `nounroll` gives the kept result above. The five crossed source rows exercise the order detector. A local listing-mutation test also exercises separate cluster arms, guarded barriers, PHASECHK predicate clobbers, load waits and operations hidden in calls. All 219 applicable cases matched the predicted outcome.

## Runtime rows

Two 160-thread CTAs per SM, 296 CTAs per launch and 18,944 CTAs per row and toolchain. A CTA allocates all 512 columns and relinquishes its permit, leaving the second CTA to wait for those columns. Four reader warps write a CTA-specific tag, hold, load and wait for the load. In `bar_dealloc` warp 0 frees after the readers' `bar.sync`. In `bar_dealloc_crossed` it frees before the barrier, leaving a window for the successor's tag to reach the readers.

| Row | Queued allocations / SM handoffs | Checked words | Bad CTAs / foreign CTAs | Foreign words |
| --- | ---: | ---: | ---: | ---: |
| `bar_dealloc` | 9,472 / 9,472 | 77,594,624 | 0 / 0 | 0 |
| `bar_dealloc_crossed` | 9,472 / 9,472 | 77,594,624 | 9,472 / 9,472 | 38,797,312 |

Both toolchains gave these counts, with `row_exit=0` in all four runs. The control's bad words all contain a foreign tag. The ordinary row is HW0 cal. for a free early enough for the successor to acquire, pass its setup barrier and write before the holder's last load. The deliberately crossed row opens that window with nominal holds 8 µs apart. The readout cannot resolve a smaller lead that leaves no time for the tag write. The cluster and mbarrier rows, and alloc and relinquish, were only compiled.

## Files

- [First assembly log](inplace/asm.log), [corrected assembly log](inplace2/asm.log), [failed row selection](inplace2/run.log) and [runtime log](inplace2/run2.log). Per version, `out-asm/` retains generated PTX, `.order`, available `.fencediff` and `toolchain.txt`. `out-run2/` also retains each runtime row's SASS and output.
- [Mutation log](mutate.log), from `python3 -I -B hardware/tests/tmem-inplace/mutate.py <work>/hwresults/1127/inplace2/out-asm /tmp/hwrec8-mutations.XXXXXX/listings` with a fresh temporary directory.
- [Hashes](sha256.txt) for the omitted assembly SASS and runtime cubins, with paths relative to `<work>/hwresults/1127/`. The saved assembly folders contain no cubins.
