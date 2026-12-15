# T1456 (tstore-fence, B300) — clean C12 placements stay fresh, racing placements go stale under load

Can a 2D tensor bulk store read stale shared bytes after the writer used `st.shared` and the two lanes crossed a CTA barrier? Which placements of `fence.proxy.async.shared::cta` prevent stale reads in this test, and does a matched delay do the same? R36 px3 and px4 used a non-tensor bulk store. This probe uses `cp.async.bulk.tensor.2d.global.shared::cta.bulk_group` and covers the placements of `Lachesis.C12Bar.tensor_store_barrier_decided` and `Lachesis.C12Bar.tensor_store_same_thread_decided`. [R36](../../index/proxies-writes.md) · [C12Bar](../../../Lachesis/Tests/Fault.lean#L625) · [Probe](../../tests/tstore-fence/README.md)

## Run

November 27, 2026, by us, on GPU 0, one NVIDIA B300 SXM6 AC with 148 SMs, driver 615.71.10 (Driver API 13040). The hand-written PTX generator emitted PTX 8.8 for `sm_103a`. Offline images used ptxas 12.9.86 and 13.3.73 at `-O3`. The third image came from the driver JIT's `cuLinkComplete` and was loaded and executed by the harness. CUDA 13.3 supplied the headers, stub and `cuobjdump`. [Device](out-run/device.txt) · [12.9 build](out-run/ptxas-12.9.build) · [13.3 build](out-run/ptxas-13.3.build)

The node command from the uploaded checkout layout was the same in both attempts, with `out-run` made unused before each invocation.

```sh
cd "$HOME/hw-tstore-fence-1127"
CUDA_VISIBLE_DEVICES=0 OUT="$HOME/hw-tstore-fence-1127/out-run" timeout 3600 bash hardware/tests/tstore-fence/run.sh > "$HOME/hw-tstore-fence-1127/run.log" 2>&1
```

The 11:43 EST run at `e523491f9` produced no GPU rows. Both offline assemblers exited 255 with `Unknown video selector: '.x'` because the user register `%tid` shadowed `%tid.x`. The JIT failed at link with `CUDA_ERROR_INVALID_PTX` (218). The 11:44–11:45 EST run at `73bb43464` renamed the user register to `%thr`. All three builds assembled, ran their full row sets and exited 0. [First run](first-run/run.log) · [Successful run](run.log)

## Placement rows and calibration

Every row ran 1,024 launches of 296 CTAs, checking 16 bytes per CTA, or 4,849,664 bytes per row and build. Each CTA's shared prefill is zero and published through a setup fence before the fresh generic stores. The four fresh words encode the launch and CTA. The destination starts at `0xff` and the harness orders prefill, launch and readback on the same stream. All 65 rows per build passed the data check, with zero untouched bytes and zero other mismatches. Every wrong byte was stale shared prefill.

The adjacent geometry mirrors C12Bar's lane assignments, writer 0 and issuer 1 with third lane 2, using 2 threads or 3 for `third_after`. Those lanes share a warp. The cross-warp geometries use writer 32, issuer 0 and third lane 64. Cross quiet launches 96 threads. Cross shared and global launch 256 and use a counted 96-thread handoff barrier, while five helper warps flood disjoint scratch addresses with bank-conflicted shared stores or global stores. The single geometry uses one thread and no handoff barrier.

Each value below is the stale byte count for ptxas 12.9.86 / 13.3.73 / JIT. A single 0 applies to all three.

| Placement | C12Bar verdict | Cross quiet | Cross shared | Cross global | Adjacent | Single |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `unfenced` | Race | 0 | 4,849,068 / 4,849,012 / 4,824,856 | 3,320,064 / 3,333,316 / 3,336,568 | 0 | 0 |
| `writer_before` | Clean | 0 | 0 | 0 | 0 | — |
| `issuer_after` | Clean | 0 | 0 | 0 | 0 | — |
| `writer_after` | Race | 0 | 4,848,544 / 4,848,696 / 4,808,812 | 3,381,752 / 3,428,580 / 3,334,920 | 0 | — |
| `issuer_before` | Race | 0 | 7,500 / 2,324 / 22,052 | 1,325,580 / 1,274,988 / 1,337,960 | 0 | — |
| `third_after` | Race | 0 | 4,849,380 / 4,849,344 / 4,832,932 | 3,412,824 / 3,429,000 / 3,412,984 | 0 | — |
| `single_fenced` | Clean | — | — | — | — | 0 |

No stale byte appeared in any placement the model calls clean. A stale byte in any of those rows would challenge the corresponding ordering. The race is real for the tensor store under load. Both floods exposed stale bytes in all four racing cross-warp placements in all three builds, including 68.46–68.80% unfenced under global pressure and 99.49–99.99% under shared pressure. A zero in a racing row is consistent with the race. Quiet cross-warp, adjacent and single-lane runs never opened a stale window after the fresh stores, even unfenced. The adjacent geometry alone cannot distinguish which lane matters if the fence acts on the warp.

All four `*_cal_stale` rows moved the copy and full wait ahead of barrier 0 and the fresh writes. Each read exactly 4,849,664 stale bytes in each build. The separate `single_cal_clean` row wrote, fenced, spun for 4,096 cycles and copied, reading zero stale bytes. These controls verify detection and establish a working copy path. The post-barrier stale window is established by the unfenced flood rows.

## Timing rows

There are nine fenced timing twins and nine matched spins per build. Each timed row measured 303,104 intervals. All timed twins and matched spins read zero stale bytes. The matching spin used the maximum measured fence interval for that build, geometry and placement, and every measured spin interval met the bound. The results files retain each timing row's minimum and maximum and the stale byte count at the bound.

| Geometry and fence site | Maximum timed interval in cycles (12.9 / 13.3 / JIT) | Comparison, all builds |
| --- | ---: | --- |
| Cross quiet, writer before | 114 / 114 / 121 | `unfenced_zero` |
| Cross quiet, issuer after | 156 / 156 / 156 | `unfenced_zero` |
| Cross shared, writer before | 5,599 / 5,790 / 5,981 | `no_stale_spin_at_fence_bound` |
| Cross shared, issuer after | 5,327 / 5,390 / 5,329 | `no_stale_spin_at_fence_bound` |
| Cross global, writer before | 2,955 / 2,933 / 2,959 | `no_stale_spin_at_fence_bound` |
| Cross global, issuer after | 2,688 / 2,632 / 2,582 | `no_stale_spin_at_fence_bound` |
| Adjacent, writer before | 115 / 115 / 121 | `unfenced_zero` |
| Adjacent, issuer after | 156 / 156 / 156 | `unfenced_zero` |
| Single, between stores and copy | 74 / 74 / 75 | `unfenced_zero` |

The sixteen fixed-spin rows substitute nominal delays of 128, 256, 512 or 1,024 cycles at the writer-before or issuer-after site under either flood. Only the shared-flood writer spins at 128, 256 and 512 left stale bytes.

| Nominal cycles | Cross shared writer stale bytes (12.9 / 13.3 / JIT) | Cross shared issuer | Cross global writer | Cross global issuer |
| ---: | ---: | ---: | ---: | ---: |
| 128 | 2,772,280 / 2,826,028 / 3,912,648 | 0 | 0 | 0 |
| 256 | 2,228,300 / 2,222,976 / 2,876,788 | 0 | 0 | 0 |
| 512 | 349,900 / 385,304 / 68,524 | 0 | 0 | 0 |
| 1,024 | 0 | 0 | 0 | 0 |

Ordering versus delay remains unresolved. Loaded timed fence intervals were 445–5,981 cycles, including the trailing wait and clock gate. The issuer-side stale window already closed at the shortest nominal 128-cycle spin under both floods, and a matched spin stayed fresh in every loaded case. No row earned `beyond_delay_candidate`. [12.9 rows](out-run/ptxas-12.9.results) · [13.3 rows](out-run/ptxas-13.3.results) · [JIT rows](out-run/jit.results)

## SASS review

A fresh reader passed the manual review of all three builds. The automatic site checker reported zero rows needing a listing-order review. The manual review followed `SR_TID.X` through predicates and branches for every thread of all 65 kernels per build. The setup fence ran only on its intended lane, and any second `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S` only on its intended lane and barrier side. Unfenced and spin rows had only the setup fence. One issuer executed `UTMASTG.2D` and its full `DEPBAR.LE SB0,0x0` wait, on the post-barrier path except in the forced-stale rows. The one-lane fenced case puts the second fence between the fresh stores and the copy.

The reader also checked that every issuer timing path reached its start clock after a post-barrier separate-word load and dependent branch. For example, ptxas 13.3's `cross_shared_issuer_after_timed` has `BAR.SYNC` at 0x0520, `LDS` at 0x0580 writing scoreboard 1, `ISETP` at 0x05a0 waiting on scoreboard 1, the branch at 0x05b0 and the start clock at 0x05c0. In all nine timed rows per build, the clocks enclose both fence instructions and a wait-all NOP that waits on the view fence's scoreboard. For ptxas 13.3's `cross_shared_writer_before_timed` the start, membar, view fence, wait and stop are at 0x0540, 0x0570, 0x0580, 0x0590 and 0x05f0, before the barrier at 0x0630. Matched spins retain the clock gates and wait-all NOP. Writer timing follows the last fresh `STS` and ends before barrier 0. The fixed-delay rows omit that NOP.

The saved lane tracer checks which lanes reach the fence and tensor-store sites and whether they passed barrier 0. The full waits and timer paths were reviewed in the disassembly. The lane tables were regenerated locally from the saved listings with the reviewer's tracer.

```sh
record=hardware/b300-2026-11-27/T1456
raw="$HOME/.lachesis/hwresults/1127/tstore/out-run"
for tag in ptxas-12.9 ptxas-13.3 jit; do
    python3 -I -B "$record/lanes-review.py" "$raw/$tag.sass" "$raw/$tag.sites"
done
```

## Files

- [Run log](run.log), [row manifest](out-run/rows.tsv), toolchain and per-build results in `out-run/`. The first failed run's log, assembler diagnostics and JIT result are in [first-run/](first-run/).
- [Lane tracer](lanes-review.py) and its tables for [12.9](out-run/ptxas-12.9.lanes), [13.3](out-run/ptxas-13.3.lanes) and [JIT](out-run/jit.lanes).
- [Hashes](sha256.txt) cover omitted harness binaries, PTX, cubins, SASS and site reports. Paths are relative to `<work>/hwresults/1127/`.
