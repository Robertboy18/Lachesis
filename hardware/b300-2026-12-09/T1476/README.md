# T1476 (B300): a peer CTA's bulk copy (from global, from the issuer's shared memory, tensor unswizzled or 128-byte swizzled, multicast) or bulk reduction into a CTA's shared memory, completing on that CTA's barrier, read by that CTA's own `tcgen05.mma`, bulk store or loads after a `.cta` wait (default, the kernels' hinted default, `.acquire.cta`, `.relaxed.cta` then `fence.acquire.cta`), the peer on the same TPC or across a 16-CTA cluster, no proxy fence: HW0 cal.; the issuer's earlier weak stores, not carried: HW+

**Question.** The rule under test (Lachesis, task): an asynchronous unit's access to shared memory, its completion included, happens in the CTA that owns that memory, so a thread waiting at the default `.cta` scope on a barrier of its own CTA is ordered after everything the completing unit did, even when another CTA issued it; what the issuing thread did before is not carried. The record asks it for the bytes in the barrier's own CTA (a multicast's chunks in other CTAs are another question: after only its own destination's completion a CTA read old peer chunks, `index/async.md`, HW+). PTX: a bulk copy's complete-tx "has .release semantics at the .cluster scope" ([S:21326–21328](../../../reference/ptx-isa-9.4.txt#L21326); the tensor copy's, [S:22492–22494](../../../reference/ptx-isa-9.4.txt#L22492); the bulk reduction's, whose element-wise reductions are `.relaxed.sys` by default, [S:21600–21609](../../../reference/ptx-isa-9.4.txt#L21600)); a multicast copy's data and "mbarrier signal" go "to the same CTA-relative offset" in each destination CTA ([S:21290–21297](../../../reference/ptx-isa-9.4.txt#L21290)); a wait without `.sem` is `.acquire` and without `.scope` is `.cta` ([S:29944–29951](../../../reference/ptx-isa-9.4.txt#L29944)); morally strong operations each name a scope including "the thread executing the other operation" ([S:7101–7103](../../../reference/ptx-isa-9.4.txt#L7101)); once a phase completes, "all threads participating in that mbarrier object can access the result of the asynchronous operations" ([S:20688–20691](../../../reference/ptx-isa-9.4.txt#L20688)); the complete-tx "does not transitively establish ordering with respect to prior instructions from the issuing thread" ([S:7240–7244](../../../reference/ptx-isa-9.4.txt#L7240)). `tcgen05.mma`'s shared memory reads are asynchronous, in the async proxy ([S:41415–41417](../../../reference/ptx-isa-9.4.txt#L41415)), as are a bulk store's and the copy's writes, so no proxy fence stands between them. S:20688–20691 stands in the completion mechanisms of asynchronous copies ([S:20642–20653](../../../reference/ptx-isa-9.4.txt#L20642)), the bulk reduction among them, and names no scope: read plainly, PTX's text grants the question's order for every unit here but `st.async` and `red.async` (T1477), and the litmus files expect `forbidden` from it; the record tests whether the machine keeps it.

Earlier records cover the receiver's generic loads (T070, T105, T1475: `.cta` and default waits; T012: `.acquire.cluster`), a DSMEM bulk copy read by the receiver's bulk store after an `.acquire.cluster` or relaxed `.cta` wait (T5007, B and H), paired MMAs and commits (T649, T653, T1074, T947) and `try_cancel` (T1224). Not yet run: the receiver's own engines (a `cta_group::1` MMA, a bulk store) reading a peer-delivered tile after a `.cta` wait, the copy kinds side by side over sizes, the edge of the landing (a signal ahead of the bytes by a swept delay, the receiver's write path contended), and the issuer's earlier stores in the same run. Is a byte ever stale?

**Program** (`hardware/tests/peer-engine-cta-wait/test.cu`, `run.sh`; T1475's harness grown). The first pass ran `test.cu` as of 337a8cf36 (two-CTA clusters, three waits, units `g`, `s`, `t`, `m`, `r`); the current `test.cu` adds unit `w`, wait `hnt` and the cluster size, run in the second pass (below), and at cluster size 2 runs the first pass's protocol; its program differs in the pair arithmetic, the placement read (the receiver's thread 0 reads `%smid`, its partner's through `ld.shared::cluster` after the cluster barrier, and adds to three counters) and the launch (`cudaLaunchKernelEx` with as many clusters as co-reside, not `__cluster_dims__(2)`). 74 two-CTA clusters, one CTA per SM (205,824 bytes of dynamic shared memory), 160 threads per CTA. In iteration `it` rank 0 (the issuer, warp 0, lane 0) delivers a tile whose every f16 half is `v = it % 4 + 1` (1.0, 2.0, 3.0, 4.0) into rank 1's tile and arrives on rank 1's `full` barrier; rank 1's lane 0 arms `full` with `mbarrier.arrive.expect_tx` for the tile's bytes, its warp waits, reads, and lane 0 hands the buffer back on rank 0's `free` (`mbarrier.arrive.release.cluster`, waited `.acquire.cluster` before the next copy). A stale unit holds the previous iteration's value; any other value counts as other. Template axes:
- **Unit** (the copy): `g`, `cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes` from a fresh 64 KiB tile of a 268 MB pool per iteration; `s`, `cp.async.bulk.shared::cluster.shared::cta…` from rank 0's own tile, filled by its warp and proxy-fenced; `t`, `cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes` from the same pool (a 2D u32 map, box S bytes); `m`, the `g` copy with `.multicast::cluster`, mask 0b11 (rank 0 receives too, on its own barrier, and waits for it); `r`, `cp.reduce.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes.add.u32` from rank 0's own tile, filled by its warp with the difference between the new and the old word (mod 2^32) and proxy-fenced, so rank 1's tile steps from the old value to the new one; `w` (second pass), `t` with 128-byte swizzle.
- **Wait** (rank 1's loop on `full`, parity `it & 1`): `def`, `mbarrier.try_wait.parity.shared::cta.b64` (PTX's default form; the kernels add a suspend-time hint, `hnt` in the second pass); `acq`, `…try_wait.parity.acquire.cta…`; `rlx`, `…try_wait.parity.relaxed.cta…` then `fence.acquire.cta`.
- **Reader**, each reading the tile last bytes first: `ld`, warp 0's 32 lanes `ld.volatile.shared` every word; `mma`, lane 0 runs `tcgen05.fence::after_thread_sync` (c70's shape) and issues one `tcgen05.mma.cta_group::1.kind::f16` (M128 N16 K16, K-major, no swizzle) per 4 KiB chunk of the tile as A, last chunk first, B a ones matrix, accumulating, then `tcgen05.commit` to a local barrier; warps 0–3 wait on it, fence, `tcgen05.ld.32x32b.x1` their rows and compare each with `v` times the elements of that row the copy wrote (a row of old elements is stale; a mixture counts as both stale and other); `bst`, lane 0 stores the tile to global with `cp.async.bulk.global.shared::cta.bulk_group` in 4 KiB pieces, last first, `commit_group`, `wait_group 0`, then `fence.proxy.async.global` and the warp checks the global copy with `ld.global.cg`.
- **Size** S: 16 B, 1 KiB, 4 KiB, 16 KiB, 64 KiB. **Flood**: 0 none; 1, rank 1's warp 4 keeps eight 16 KiB bulk copies from a 64 MB global pool into its own shared memory in flight, half reissued while the other half lands (T1054's lever on the receiver's write path); 2, that and rank 0's warp 1 streaming weak `st.shared::cluster.v4` stores into 8 KiB of rank 1's shared memory (the cluster network the peer copy uses).
- **Mode**: `q`, the question, 20,000 iterations (1,480,000 tiles per row); `cal`, the calibration, 2,000 iterations: rank 0's lane 0 sends `mbarrier.arrive.relaxed.cluster.shared::cluster` to rank 1's `iss` barrier right after issuing the copy (dly ≥ 0) or −dly cycles before issuing it (dly < 0), and rank 1 runs the same wait loop on `iss` instead of `full`, spins dly cycles, reads with the same reader, and only then waits on `full`, recording the cycles from its read's start to `full`'s completion (the gap, whose floor is the read's own time); dly ∈ {−512, −256, −128, −64, 0, 64, 128, 256, 512, 1,024, 2,048, 4,096, 8,192, 16,384} for `def` and {−256, 0} for `acq` and `rlx`; `neg` (`ld` rows), 2,000 iterations: before the copy, rank 0's lane 0 stores `it + 1` with a weak `st.shared::cluster` to a word of rank 1 and with a weak `st.global` to a word rank 1 loaded into L1 (`ld.global.ca`) before its wait; right after the wait rank 1 reads both (`ld.volatile.shared`, `ld.global.ca`), then the tile; `poll` (`mma` and `bst` rows, `def`), 2,000 iterations, a diagnostic: no wait; warp 0 polls every word, last first, with `ld.volatile.shared` until it holds the copy's value, then the engine reads.

A tile is mixed when it holds both stale and fresh units: a read inside the landing. Each program runs the whole plan (`main`): per unit, wait, reader, size and flood, the question row, its calibration rows, then its `neg` or `poll` row, so every question row's calibration fires (or not) in the same process.

Toolchains: ptxas 13.3 (V13.3.73), 13.2 (V13.2.78), 13.1 (V13.1.115), 13.0 (V13.0.88) and 12.9 (V12.9.86) for `sm_103a`, and the driver JIT from `compute_103a` PTX (nvcc 13.3; driver 620.70.10, CUDA 13.5 driver API). Units `g`, `s`, `t`, `m` ran as the default plan (00:09–00:20 EST, `outputs/run-test-*.txt`); unit `r` was added to the source afterwards and ran alone (`test 20000 2000 r`, 00:20–00:24, `outputs/run-test-r-*.txt`), from a build whose other 36 kernels per build are byte-identical in SASS, and in the JIT's PTX, to the first run's.

**Result** (`outputs/run-test-*.txt`, `outputs/run-test-r-*.txt`; `summarize.py` sums them in `outputs/summary.txt`). Every process exited 0. Question rows: stale tiles of all tiles per unit, reader and wait, over five sizes, three floods and 6 builds; no tile held any other value:

| unit | reader | `def` wait | `acq` wait | `rlx` wait | poll, then the reader |
|---|---|---|---|---|---|
| g | ld | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | - |
| g | mma | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| g | bst | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| s | ld | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | - |
| s | mma | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| s | bst | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| t | ld | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | - |
| t | mma | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| t | bst | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| m | ld | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | - |
| m | mma | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| m | bst | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| r | ld | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | - |
| r | mma | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |
| r | bst | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 13,320,000 |

Calibration rows, run in the same process right after each question row with its unit, wait, reader, size and flood: rows that read any stale tile, of all and of those with the signal sent after the issue (dly ≥ 0); stale and mixed tiles; the largest dly ≥ 0 still reading a stale byte; the smallest gap (cycles from the read's start to the reader seeing `full` complete) of a stale tile:

| unit | reader | wait | rows firing (all; dly >= 0) | stale tiles | mixed tiles | latest dly >= 0 still stale | smallest stale gap |
|---|---|---|---|---|---|---|---|
| g | ld | def | 842/1260; 495/900 | 80,372,673 of 186,480,000 | 63,397,861 | 4096 | 282 |
| g | ld | acq | 171/180; 81/90 | 20,664,594 of 26,640,000 | 15,374,692 | 0 | 282 |
| g | ld | rlx | 168/180; 78/90 | 20,643,646 of 26,640,000 | 15,391,000 | 0 | 282 |
| g | mma | def | 875/1260; 515/900 | 94,004,481 of 186,480,000 | 43,843,906 | 4096 | 277 |
| g | mma | acq | 175/180; 85/90 | 22,498,275 of 26,640,000 | 8,321,685 | 0 | 277 |
| g | mma | rlx | 175/180; 85/90 | 22,443,014 of 26,640,000 | 8,328,619 | 0 | 277 |
| g | bst | def | 865/1260; 510/900 | 75,038,850 of 186,480,000 | 47,450,646 | 8192 | 265 |
| g | bst | acq | 172/180; 82/90 | 19,162,881 of 26,640,000 | 10,493,356 | 0 | 265 |
| g | bst | rlx | 170/180; 80/90 | 19,093,736 of 26,640,000 | 10,507,925 | 0 | 265 |
| s | ld | def | 722/1260; 373/900 | 96,478,721 of 186,480,000 | 74,709,641 | 8192 | 282 |
| s | ld | acq | 156/180; 66/90 | 22,464,326 of 26,640,000 | 15,840,885 | 0 | 282 |
| s | ld | rlx | 156/180; 66/90 | 22,480,007 of 26,640,000 | 15,849,370 | 0 | 282 |
| s | mma | def | 737/1260; 377/900 | 100,161,089 of 186,480,000 | 52,043,435 | 8192 | 277 |
| s | mma | acq | 156/180; 66/90 | 23,059,489 of 26,640,000 | 9,996,825 | 0 | 277 |
| s | mma | rlx | 156/180; 66/90 | 23,059,102 of 26,640,000 | 10,002,668 | 0 | 278 |
| s | bst | def | 705/1260; 348/900 | 87,167,802 of 186,480,000 | 55,416,123 | 4096 | 267 |
| s | bst | acq | 150/180; 60/90 | 20,062,006 of 26,640,000 | 11,129,458 | 0 | 267 |
| s | bst | rlx | 150/180; 60/90 | 20,080,449 of 26,640,000 | 11,131,064 | 0 | 287 |
| t | ld | def | 877/1260; 524/900 | 80,437,190 of 186,480,000 | 63,241,545 | 4096 | 282 |
| t | ld | acq | 171/180; 81/90 | 20,704,558 of 26,640,000 | 15,391,752 | 0 | 282 |
| t | ld | rlx | 168/180; 78/90 | 20,676,901 of 26,640,000 | 15,404,107 | 0 | 283 |
| t | mma | def | 921/1260; 561/900 | 94,100,878 of 186,480,000 | 43,893,713 | 4096 | 277 |
| t | mma | acq | 179/180; 89/90 | 22,481,194 of 26,640,000 | 8,320,479 | 0 | 277 |
| t | mma | rlx | 179/180; 89/90 | 22,398,085 of 26,640,000 | 8,309,244 | 0 | 277 |
| t | bst | def | 917/1260; 557/900 | 75,250,073 of 186,480,000 | 47,515,453 | 8192 | 265 |
| t | bst | acq | 174/180; 84/90 | 19,185,824 of 26,640,000 | 10,613,752 | 0 | 265 |
| t | bst | rlx | 172/180; 82/90 | 19,084,597 of 26,640,000 | 10,668,813 | 0 | 287 |
| m | ld | def | 863/1260; 513/900 | 82,271,157 of 186,480,000 | 64,314,193 | 4096 | 283 |
| m | ld | acq | 171/180; 81/90 | 21,041,510 of 26,640,000 | 15,390,290 | 0 | 283 |
| m | ld | rlx | 168/180; 78/90 | 21,048,468 of 26,640,000 | 15,409,975 | 0 | 282 |
| m | mma | def | 900/1260; 540/900 | 95,624,510 of 186,480,000 | 43,633,629 | 4096 | 277 |
| m | mma | acq | 178/180; 88/90 | 22,879,927 of 26,640,000 | 8,576,952 | 0 | 277 |
| m | mma | rlx | 178/180; 88/90 | 22,874,664 of 26,640,000 | 8,548,324 | 0 | 277 |
| m | bst | def | 890/1260; 535/900 | 76,392,124 of 186,480,000 | 47,635,369 | 8192 | 265 |
| m | bst | acq | 172/180; 82/90 | 19,356,992 of 26,640,000 | 10,416,589 | 0 | 265 |
| m | bst | rlx | 172/180; 82/90 | 19,338,449 of 26,640,000 | 10,396,942 | 0 | 265 |
| r | ld | def | 750/1260; 392/900 | 101,084,738 of 186,480,000 | 76,041,207 | 8192 | 283 |
| r | ld | acq | 156/180; 66/90 | 23,034,277 of 26,640,000 | 15,719,273 | 0 | 285 |
| r | ld | rlx | 156/180; 66/90 | 23,038,900 of 26,640,000 | 15,715,659 | 0 | 282 |
| r | mma | def | 769/1260; 409/900 | 103,273,714 of 186,480,000 | 54,560,881 | 8192 | 277 |
| r | mma | acq | 162/180; 72/90 | 23,075,547 of 26,640,000 | 9,751,700 | 0 | 277 |
| r | mma | rlx | 161/180; 71/90 | 23,075,419 of 26,640,000 | 9,765,321 | 0 | 277 |
| r | bst | def | 730/1260; 370/900 | 91,295,173 of 186,480,000 | 56,946,100 | 8192 | 290 |
| r | bst | acq | 156/180; 66/90 | 20,359,242 of 26,640,000 | 10,977,008 | 0 | 290 |
| r | bst | rlx | 156/180; 66/90 | 20,364,605 of 26,640,000 | 10,974,956 | 0 | 287 |

Every one of the 540 question shapes (unit, wait, reader, size, flood) of units `g`, `s`, `t`, `m` per build had its own calibration fire with the signal sent before the issue; with the signal sent after the issue, 446 to 489 of the 540 did (`summarize.py`'s `edge` lines per build below), every flood-2 shape among them; of unit `r`'s 135 shapes per build all fired before the issue and 100 to 105 after it (`edge r`); those that did not are copies of 16 B to 4 KiB without the cluster-network flood, which landed before a relaxed arrive sent after them was seen. For those shapes a calibration firing before the issue shows only that the reader reads memory; that the same reader would catch a late byte there is an inference from the flood-2 shapes of the same unit, wait, reader and size, whose calibrations fired after the issue. Stale tiles were read as few as 265 to 290 cycles before the reader saw the completion, the gap's floor (the read and a `full` try_wait that succeeds at once: the gap's mean is 287 cycles for a 16-byte `ld` row at dly 16,384, every byte long landed), and mixed tiles (some units landed, some not) occurred in every combination: the calibration resolves the landing's edge, a byte landing after the reader's first read of it being caught. The poll rows (generic loads saw every byte, then the engine read) read no stale byte.

```
edge run-test-13.3.txt shapes 540 cal fired before issue 540 after issue 446 not after, by flood {0: 76, 1: 18} by size {16: 32, 1024: 42, 4096: 20}
edge run-test-12.9.txt shapes 540 cal fired before issue 540 after issue 450 not after, by flood {0: 72, 1: 18} by size {16: 33, 1024: 36, 4096: 21}
edge run-test-13.0.txt shapes 540 cal fired before issue 540 after issue 456 not after, by flood {0: 66, 1: 18} by size {16: 27, 1024: 36, 4096: 21}
edge run-test-13.1.txt shapes 540 cal fired before issue 540 after issue 489 not after, by flood {0: 33, 1: 18} by size {16: 22, 1024: 22, 4096: 7}
edge run-test-13.2.txt shapes 540 cal fired before issue 540 after issue 482 not after, by flood {0: 40, 1: 18} by size {16: 21, 1024: 26, 4096: 11}
edge run-test-jit.txt shapes 540 cal fired before issue 540 after issue 486 not after, by flood {0: 36, 1: 18} by size {16: 23, 1024: 24, 4096: 7}
edge run-test-r-13.3.txt shapes 135 cal fired before issue 135 after issue 102 not after, by flood {0: 18, 1: 15} by size {16: 18, 1024: 15}
edge run-test-r-12.9.txt shapes 135 cal fired before issue 135 after issue 105 not after, by flood {0: 15, 1: 15} by size {16: 18, 1024: 12}
edge run-test-r-13.0.txt shapes 135 cal fired before issue 135 after issue 100 not after, by flood {0: 18, 1: 17} by size {16: 18, 1024: 17}
edge run-test-r-13.1.txt shapes 135 cal fired before issue 135 after issue 100 not after, by flood {0: 18, 1: 17} by size {16: 18, 1024: 17}
edge run-test-r-13.2.txt shapes 135 cal fired before issue 135 after issue 103 not after, by flood {0: 17, 1: 15} by size {16: 18, 1024: 14}
edge run-test-r-jit.txt shapes 135 cal fired before issue 135 after issue 102 not after, by flood {0: 18, 1: 15} by size {16: 18, 1024: 15}
```

Negative rows (`ld` rows' mode 2, every unit and wait): the issuer's weak stores made before the copy, read right after the wait:

| flood | size | issuer's shared store stale | issuer's global store stale |
|---|---|---|---|
| 0 | 16 | 0 of 13,320,000 | 13,315,509 of 13,320,000 |
| 0 | 1024 | 0 of 13,320,000 | 13,315,416 of 13,320,000 |
| 0 | 4096 | 0 of 13,320,000 | 13,314,083 of 13,320,000 |
| 0 | 16384 | 0 of 13,320,000 | 13,313,493 of 13,320,000 |
| 0 | 65536 | 0 of 13,320,000 | 13,304,745 of 13,320,000 |
| 1 | 16 | 0 of 13,320,000 | 13,314,159 of 13,320,000 |
| 1 | 1024 | 0 of 13,320,000 | 13,313,983 of 13,320,000 |
| 1 | 4096 | 0 of 13,320,000 | 13,314,043 of 13,320,000 |
| 1 | 16384 | 0 of 13,320,000 | 13,312,260 of 13,320,000 |
| 1 | 65536 | 0 of 13,320,000 | 13,303,350 of 13,320,000 |
| 2 | 16 | 2,470,274 of 13,320,000 | 13,314,794 of 13,320,000 |
| 2 | 1024 | 1,931,643 of 13,320,000 | 13,314,840 of 13,320,000 |
| 2 | 4096 | 121,680 of 13,320,000 | 13,313,860 of 13,320,000 |
| 2 | 16384 | 1 of 13,320,000 | 13,312,995 of 13,320,000 |
| 2 | 65536 | 0 of 13,320,000 | 13,307,844 of 13,320,000 |
**Second pass** (`outputs/pass2/`, the current `test.cu`, after the record check; 01:14–01:34 EST). Three additions, each run in the same plan as the first pass (question rows, their calibrations in the same process, then the `neg` or `poll` row), on the same six builds:
- **Unit `w`**: the `t` copy with `CU_TENSOR_MAP_SWIZZLE_128B`, the layout c70's MMA reads (its shared-memory descriptors carry layout type 2, 128-byte swizzle, K:c70-blackwell-gemm:1350): the pool viewed as 128-byte rows, box 32 words by S/128 rows (at most 256), so a 64 KiB tile takes two boxes, both completing on `full`. The readers see the same values (every word of a tile is equal), so the swizzle moves bytes, not the answer; the MMA reader keeps the unswizzled descriptor (the uniform values make its result the same), so the swizzle is tested on the copy's side only. At 16 B the box is one 16-byte row, which the swizzle leaves in place, so there `w` is `t`; from 1 KiB up it moves the 16-byte chunks of seven rows in every eight.
- **Wait `hnt`**: the kernels' spelling, CUTLASS's `ClusterBarrier::wait` (K:c70-blackwell-gemm:674–682; 37 of fa4-1cta's 44 `try_wait`s and 47 of fa4-clc-causal's 54 pass the same `10000000`, the others being unhinted `.acquire.cta` loops, `acq` here); its calibrations, as `acq`'s and `rlx`'s, at dly −256 and 0: `{ .reg .pred P1; LAB_WAIT: mbarrier.try_wait.parity.shared::cta.b64 P1, [full], parity, 10000000; @P1 bra DONE; bra LAB_WAIT; DONE: }`.
- **Cluster size K**: the kernel reads `%cluster_nctarank`; rank r < K/2 issues to rank r ^ (K − 1) = K − 1 − r, its mirror rank (the multicast's mask is the two of them), every CTA in a pair, launched with `cudaLaunchKernelEx` (non-portable sizes allowed) as many clusters as co-reside; each row reports the pairs whose two SMs share `smid >> 1` and the pairs' smallest and largest `smid` gap. K = 16 ran every unit with `def` and `hnt` on the six builds, K = 8 and K = 4 on ptxas 13.3.

Placement, per launch (`same_tpc_pairs`, `dsmid_min`, `dsmid_max` in every row):

| cluster | pairs per launch | pairs whose SMs share `smid >> 1` | `smid` gap of a pair | rows |
|---|---|---|---|---|
| K=2 | 74 | 74 | 1-1 | 11520 |
| K=4 (13.3) | 66 | 0 | 5-17 | 5220 |
| K=8 (13.3) | 60 | 0 | 13-49 | 5220 |
| K=16 | 56 | 0 | 15-107 | 31320 |

Question rows (stale tiles of all, five sizes, three floods; K = 2 and K = 16 over six builds, K = 8 and K = 4 over ptxas 13.3; no tile held another value):

| unit | reader | K = 2 `hnt` | K = 16 `def` | K = 16 `hnt` | K = 8 `def` | K = 8 `hnt` | K = 4 `def` | K = 4 `hnt` |
|---|---|---|---|---|---|---|---|---|
| g | ld | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| g | mma | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| g | bst | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| s | ld | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| s | mma | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| s | bst | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| t | ld | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| t | mma | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| t | bst | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| m | ld | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| m | mma | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| m | bst | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| r | ld | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| r | mma | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| r | bst | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| w | ld | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| w | mma | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |
| w | bst | 0 of 133,200,000 | 0 of 100,800,000 | 0 of 100,800,000 | 0 of 18,000,000 | 0 of 18,000,000 | 0 of 19,800,000 | 0 of 19,800,000 |

Unit `w` at K = 2 with the first pass's waits:

| unit | reader | `def` | `acq` | `rlx` |
|---|---|---|---|---|
| w | ld | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 |
| w | mma | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 |
| w | bst | 0 of 133,200,000 | 0 of 133,200,000 | 0 of 133,200,000 |

Poll rows (no wait; generic loads saw every byte, then the engine read): every one read 0 stale (`outputs/pass2/summary.txt`). Negative rows (`ld`, every unit and wait, each cluster size): the issuer's weak `st.global` before the copy read stale in 286,030,241 of 286,200,000 reads; its weak `st.shared::cluster` into the receiver in 7,360,680, all under flood 2 at 16 B to 4 KiB, at every cluster size (K = 2: 1,385,235 of 7,992,000 at 16 B; K = 16: 1,618,938 of 8,064,000), and in none of the 190,800,000 reads without flood 2 (HW+, as in the first pass). Calibration rows, per cluster size, unit and wait over readers, sizes and floods (rows firing, all and with the signal after the issue; stale and mixed tiles; the latest dly ≥ 0 still stale; the smallest gap of a stale tile):

| cluster | unit | wait | rows firing (all; dly >= 0) | stale tiles | mixed tiles | latest dly >= 0 still stale | smallest stale gap |
|---|---|---|---|---|---|---|---|
| K=2 | g | hnt | 505/540; 235/270 | 63,307,527 of 79,920,000 | 34,786,377 | 0 | 265 |
| K=2 | s | hnt | 462/540; 192/270 | 65,858,101 of 79,920,000 | 37,108,549 | 0 | 263 |
| K=2 | t | hnt | 504/540; 234/270 | 63,094,251 of 79,920,000 | 34,840,135 | 0 | 265 |
| K=2 | m | hnt | 506/540; 236/270 | 63,647,365 of 79,920,000 | 34,847,348 | 0 | 263 |
| K=2 | r | hnt | 476/540; 206/270 | 66,510,115 of 79,920,000 | 36,381,073 | 0 | 277 |
| K=2 | w | def | 2542/3780; 1466/2700 | 268,990,769 of 559,440,000 | 158,828,239 | 4096 | 265 |
| K=2 | w | acq | 512/540; 242/270 | 66,967,406 of 79,920,000 | 34,381,540 | 0 | 265 |
| K=2 | w | rlx | 512/540; 242/270 | 66,974,186 of 79,920,000 | 34,459,061 | 0 | 263 |
| K=2 | w | hnt | 512/540; 242/270 | 66,956,078 of 79,920,000 | 34,498,303 | 0 | 265 |
| K=4 (13.3) | g | def | 421/630; 241/450 | 37,344,242 of 83,160,000 | 22,408,744 | 4096 | 265 |
| K=4 (13.3) | g | hnt | 86/90; 41/45 | 9,232,673 of 11,880,000 | 4,879,384 | 0 | 265 |
| K=4 (13.3) | s | def | 348/630; 168/450 | 37,156,999 of 83,160,000 | 27,120,218 | 8192 | 277 |
| K=4 (13.3) | s | hnt | 74/90; 29/45 | 8,421,232 of 11,880,000 | 5,578,310 | 0 | 285 |
| K=4 (13.3) | t | def | 420/630; 240/450 | 37,245,262 of 83,160,000 | 22,435,811 | 4096 | 277 |
| K=4 (13.3) | t | hnt | 86/90; 41/45 | 9,252,458 of 11,880,000 | 4,931,575 | 0 | 277 |
| K=4 (13.3) | m | def | 421/630; 241/450 | 37,665,314 of 83,160,000 | 22,414,958 | 4096 | 263 |
| K=4 (13.3) | m | hnt | 86/90; 41/45 | 9,269,577 of 11,880,000 | 4,917,423 | 0 | 263 |
| K=4 (13.3) | r | def | 358/630; 178/450 | 38,393,140 of 83,160,000 | 27,824,466 | 8192 | 277 |
| K=4 (13.3) | r | hnt | 76/90; 31/45 | 8,421,624 of 11,880,000 | 5,582,863 | 0 | 277 |
| K=4 (13.3) | w | def | 420/630; 240/450 | 37,070,785 of 83,160,000 | 21,166,834 | 4096 | 267 |
| K=4 (13.3) | w | hnt | 86/90; 41/45 | 9,321,060 of 11,880,000 | 4,815,975 | 0 | 277 |
| K=8 (13.3) | g | def | 424/630; 244/450 | 33,953,340 of 75,600,000 | 20,896,147 | 8192 | 265 |
| K=8 (13.3) | g | hnt | 86/90; 41/45 | 8,305,696 of 10,800,000 | 4,518,420 | 0 | 265 |
| K=8 (13.3) | s | def | 356/630; 178/450 | 34,938,883 of 75,600,000 | 25,143,297 | 8192 | 277 |
| K=8 (13.3) | s | hnt | 74/90; 29/45 | 7,919,929 of 10,800,000 | 5,116,175 | 0 | 285 |
| K=8 (13.3) | t | def | 423/630; 243/450 | 33,737,830 of 75,600,000 | 20,732,021 | 8192 | 277 |
| K=8 (13.3) | t | hnt | 86/90; 41/45 | 8,305,633 of 10,800,000 | 4,540,401 | 0 | 277 |
| K=8 (13.3) | m | def | 424/630; 244/450 | 33,970,503 of 75,600,000 | 20,633,034 | 8192 | 263 |
| K=8 (13.3) | m | hnt | 86/90; 41/45 | 8,348,252 of 10,800,000 | 4,548,499 | 0 | 263 |
| K=8 (13.3) | r | def | 363/630; 183/450 | 35,871,897 of 75,600,000 | 25,819,376 | 8192 | 277 |
| K=8 (13.3) | r | hnt | 76/90; 31/45 | 7,878,603 of 10,800,000 | 5,101,359 | 0 | 277 |
| K=8 (13.3) | w | def | 423/630; 243/450 | 33,628,085 of 75,600,000 | 19,454,256 | 8192 | 269 |
| K=8 (13.3) | w | hnt | 83/90; 38/45 | 8,405,610 of 10,800,000 | 4,412,082 | 0 | 277 |
| K=16 | g | def | 2718/3780; 1638/2700 | 195,663,041 of 423,360,000 | 117,259,470 | 8192 | 265 |
| K=16 | g | hnt | 518/540; 248/270 | 47,698,360 of 60,480,000 | 25,253,797 | 0 | 265 |
| K=16 | s | def | 2083/3780; 1018/2700 | 192,057,983 of 423,360,000 | 140,727,628 | 8192 | 277 |
| K=16 | s | hnt | 442/540; 172/270 | 44,251,757 of 60,480,000 | 28,844,978 | 0 | 282 |
| K=16 | t | def | 2742/3780; 1662/2700 | 195,498,756 of 423,360,000 | 117,310,750 | 8192 | 265 |
| K=16 | t | hnt | 526/540; 256/270 | 48,046,516 of 60,480,000 | 25,375,701 | 0 | 265 |
| K=16 | m | def | 2778/3780; 1698/2700 | 196,917,913 of 423,360,000 | 117,368,855 | 8192 | 263 |
| K=16 | m | hnt | 526/540; 256/270 | 48,076,575 of 60,480,000 | 25,196,304 | 0 | 263 |
| K=16 | r | def | 2117/3780; 1044/2700 | 197,064,946 of 423,360,000 | 144,860,042 | 8192 | 265 |
| K=16 | r | hnt | 442/540; 172/270 | 44,498,233 of 60,480,000 | 28,981,152 | 0 | 282 |
| K=16 | w | def | 2777/3780; 1697/2700 | 198,999,457 of 423,360,000 | 115,373,841 | 8192 | 265 |
| K=16 | w | hnt | 524/540; 254/270 | 48,369,362 of 60,480,000 | 24,697,355 | 0 | 265 |

```
edge run-test-hnt-12.9.txt shapes 270 cal fired before issue 270 after issue 227 not after, by flood {0: 32, 1: 11} by size {16: 16, 1024: 18, 4096: 9}
edge run-test-hnt-13.0.txt shapes 270 cal fired before issue 270 after issue 226 not after, by flood {0: 33, 1: 11} by size {16: 16, 1024: 19, 4096: 9}
edge run-test-hnt-13.1.txt shapes 270 cal fired before issue 270 after issue 228 not after, by flood {0: 31, 1: 11} by size {16: 15, 1024: 18, 4096: 9}
edge run-test-hnt-13.2.txt shapes 270 cal fired before issue 270 after issue 226 not after, by flood {0: 33, 1: 11} by size {16: 16, 1024: 19, 4096: 9}
edge run-test-hnt-13.3.txt shapes 270 cal fired before issue 270 after issue 221 not after, by flood {0: 38, 1: 11} by size {16: 19, 1024: 20, 4096: 10}
edge run-test-hnt-jit.txt shapes 270 cal fired before issue 270 after issue 217 not after, by flood {0: 42, 1: 11} by size {16: 19, 1024: 22, 4096: 12}
edge run-test-k16-12.9.txt shapes 540 cal fired before issue 540 after issue 472 not after, by flood {0: 36, 1: 32} by size {16: 24, 1024: 24, 4096: 20}
edge run-test-k16-13.0.txt shapes 540 cal fired before issue 540 after issue 472 not after, by flood {0: 36, 1: 32} by size {16: 24, 1024: 24, 4096: 20}
edge run-test-k16-13.1.txt shapes 540 cal fired before issue 540 after issue 471 not after, by flood {0: 41, 1: 28} by size {16: 26, 1024: 26, 4096: 17}
edge run-test-k16-13.2.txt shapes 540 cal fired before issue 540 after issue 423 not after, by flood {0: 89, 1: 28} by size {16: 40, 1024: 47, 4096: 30}
edge run-test-k16-13.3.txt shapes 540 cal fired before issue 540 after issue 467 not after, by flood {0: 45, 1: 28} by size {16: 28, 1024: 27, 4096: 18}
edge run-test-k16-jit.txt shapes 540 cal fired before issue 540 after issue 414 not after, by flood {0: 98, 1: 28} by size {16: 40, 1024: 47, 4096: 39}
edge run-test-k4-13.3.txt shapes 540 cal fired before issue 540 after issue 448 not after, by flood {0: 64, 1: 28} by size {16: 40, 1024: 32, 4096: 20}
edge run-test-k8-13.3.txt shapes 540 cal fired before issue 540 after issue 443 not after, by flood {0: 69, 1: 28} by size {16: 40, 1024: 36, 4096: 21}
edge run-test-w-12.9.txt shapes 135 cal fired before issue 135 after issue 120 not after, by flood {0: 15} by size {16: 3, 1024: 6, 4096: 6}
edge run-test-w-13.0.txt shapes 135 cal fired before issue 135 after issue 120 not after, by flood {0: 15} by size {16: 3, 1024: 6, 4096: 6}
edge run-test-w-13.1.txt shapes 135 cal fired before issue 135 after issue 121 not after, by flood {0: 14} by size {16: 3, 1024: 6, 4096: 5}
edge run-test-w-13.2.txt shapes 135 cal fired before issue 135 after issue 120 not after, by flood {0: 15} by size {16: 3, 1024: 6, 4096: 6}
edge run-test-w-13.3.txt shapes 135 cal fired before issue 135 after issue 127 not after, by flood {0: 8} by size {16: 3, 1024: 3, 4096: 2}
edge run-test-w-jit.txt shapes 135 cal fired before issue 135 after issue 120 not after, by flood {0: 15} by size {16: 3, 1024: 6, 4096: 6}
```

**SASS** (`sass-excerpts.txt`: every kernel of every build, from the receiver's wait to its reader; `audit.py`). In each of the 270 kernels (45 per build, six builds) the question wait is one `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop, and between its exit and the reader (`UTCHMMA` for `mma`, `UBLKCP.G.S` for `bst`, the first unpredicated `LDS` of the tile for `ld`) there is no `MEMBAR`, `CCTL`, `FENCE`, `DEPBAR`, `ERRBAR`, `BAR`, `WARPSYNC`, `NANOSLEEP` or other `SYNCS`, and in the `mma` and `bst` kernels no other memory access and no wait on a memory scoreboard. In the 90 `ld` kernels the negative mode's two reads (`@P0 LDG.E.STRONG.SM`, `@P0 LDS`) sit there, with the two compares waiting on their scoreboards, all predicated on `P0` (mode 2): in `q` and `cal` rows they issue no access, and the calibration rows run the same instructions as the question rows (the iss barrier's address and the spin, skipped at dly 0, aside). The default and `.acquire.cta` waits compile to identical kernels in every build; `.relaxed.cta` with `fence.acquire.cta` differs from them only in `NOP`s and, after the loop, in the result counters (`REDG` becoming `ATOMG`, offline builds): `fence.acquire.cta` emits no instruction, so the three waits are one machine test with three spellings. Second pass (`sass-excerpts-pass2.txt`, `outputs/pass2/audit.txt`): 432 kernels (72 per build: six units, four waits, three readers), the same result: the 288 `mma` and `bst` kernels clean, the 144 `ld` kernels holding only the predicated negative reads. `hnt` compiles to its own loop: a first TRYWAIT whose failure branches to an out-of-line loop of TRYWAIT, `NANOSLEEP.SYNCS 0x989680` (the hint) and a plain `SYNCS.PHASECHK.TRANS64` probe, either of which can end the wait, rejoining the default's path before the reader (the default's out-of-line loop is `YIELD` and TRYWAIT); `def` and `acq` stay identical. `audit.py` now also checks each wait's out-of-line loop (only the wait, `YIELD` or the hint's sleep and probe, register moves and branches, rejoining after the wait and no later than the reader): every kernel of both passes and of T1477 passes (`ool=` and `rejoin=` in the audits; the first pass's `outputs/audit.txt` and `sass-excerpts.txt` regenerated with it).

**Caveats.**
- The calibration catches bytes not yet landed, not a lag in a proxy's view after landing (T5007's and T1475's caveat): the zeros bound what it sees. It sees down to the gap's floor: stale tiles were read as few as 265 cycles (263 in the second pass) before the reader saw the completion, the read and an immediately successful try_wait.
- At dly ≥ 0 the small copies (16 B to 4 KiB) without the cluster-network flood often landed before a relaxed arrive sent after them was seen, so for 51 to 94 of the 540 question shapes per build (second pass: 42 to 53 of 270 for `hnt`, 8 to 15 of 135 for `w`, 68 to 126 of 540 at K = 16, 92 and 97 of 540 at K = 4 and 8) the calibration fired only with the signal sent before the issue, which shows the reader reads memory, not that it would catch a late byte of that shape; that it would is inferred from the same unit, wait, reader and size under flood 2, whose calibrations fired after the issue.
- The issuer's shared-store negative was stale only with flood 2, at 16 B to 4 KiB (and in one read at 16 KiB); without flood 2 the weak `st.shared::cluster` landed before the copy in every one of 133,200,000 reads. Its absence elsewhere is not evidence of an order (PTX grants none, S:7240–7244).
- The MMA reader reads the tile as A in 4 KiB chunks against a ones B; for S < 4 KiB one chunk, of which the copied elements count. The bulk store reads in 4 KiB pieces (one piece of S for S < 4 KiB). The tensor copies are 2D, unswizzled (`t`) or 128-byte swizzled (`w`): no other swizzle, no im2col, no higher-dimensional map, no tensor multicast; the multicast copy is from global, its mask the issuer and its one receiver; the bulk reduction is `.add.u32` with the default semantics only. No `.cta_group::2` MMA (T649, T653, T1074, T947 cover the paired forms).
- B300 only, GPUs 6 and 2 through `bus run` backfill (entries `user-20261210-000906-…` and `…-000926-…`; unit `r` on GPU 6, `…-002045-…`), each shared with another member's process (`outputs/gpu-*.txt`, `outputs/r-gpu-*.txt`). A first pass of the same binaries (identical SASS and PTX) ran 23:55–00:09 on GPU 0, outside this job's board entries by a device-index slip (`run.sh` then forced index 0), and was stopped; its finished builds (13.3, 13.1, 12.9: 660 question and poll rows each) and partial ones (13.2: 558 rows; 13.0: 2; the JIT none) read 0 stale in all 2,540 question and poll rows (`<hw-outputs>/t1476/pass0/`).
- Placement: at K = 2 every pair's two SMs shared `smid >> 1` (gap 1), one TPC on the usual numbering; at K = 4, 8 and 16 no pair's did (gaps in the table). The GPC or CPC of an SM is not readable from the kernel; the `smid` gap stands for distance. Cluster sizes 4 to 16 ran with `def` and `hnt` only (the other two waits compile to `def`'s program), and 4 and 8 on one build.
- Second pass through `bus run` backfill: entries `user-20261210-011355-…` (GPU 0: `hnt`, `w`, K = 8 and 4, K = 16 on ptxas 13.2 and the JIT) and `…-011440-…` (GPU 2: K = 16 on ptxas 13.3, 12.9, 13.0 and 13.1) (`outputs/pass2/bus-*.txt`, `*gpu-*.txt`). An earlier run of the same plan and binaries but one (entries `…-004449-…` on GPUs 1 and 2, `…-005200-…` and `…-005737-…` on GPU 1, 00:44–01:05), whose receiver read its partner's `%smid` before the cluster barrier, unordered with the partner's write, gave the same placement and 0 stale of 8,586,000,000 question tiles and 192,960,000 poll tiles; it is kept in `<hw-outputs>/t1476/pass2a/`, and the tables are the rerun's. Unit `w` first ran from an intermediate source (the first pass's plus `w`; entries `…-002925-…`, `…-003135-…`, GPU 1, 00:29–00:38), 0 stale of 1,198,800,000 question tiles and 26,640,000 poll tiles, kept in `<hw-outputs>/t1476/w-pre/`. The K = 8 and K = 4 files carry no GPU log of their own: they ran in entry `…-011355-…` on GPU 0 after `w` (01:20:56–01:25:37, `<hw-outputs>/t1476/pass2/c6/k8`, `k4`).
- The H200 was not reachable from this node. To run there: `ARCH=90a run.sh build OUT`, then `run.sh run OUT GPU 20000 2000 test gstmrw darh lb` (no MMA reader; the program refuses it before sm_100), `run.sh run OUT GPU 20000 2000 test gstmrw dh lb 16,1024,4096,16384,65536 0,1,2 -512,-256,-128,-64,0,64,128,256,512,1024,2048,4096,8192,16384 16` (16-CTA clusters) and the same two for `st-red` (`st-red sr darh la`, `st-red sr dh la 1,32,1024 0,1,2 -512,-256,-128,-64,0,64,128,256,512,1024,2048,4096 16`).

**Meaning.** On the B300, a `.cta`-scoped wait (default, `.acquire.cta`, or relaxed with `fence.acquire.cta`, one program as compiled; and the kernels' hinted default, its own program) on a CTA's own barrier ordered that CTA's later `cta_group::1` MMA, bulk store and generic loads behind every byte of a peer CTA's completed bulk copy (global, shared, tensor unswizzled or 128-byte swizzled, or multicast source) or bulk reduction, 16 B to 64 KiB, the peer on the same TPC or across a 16-CTA cluster, last bytes first, with the receiver's own copies and the cluster network contended, in six builds; no proxy fence stood between the wait and the engines. The same reads behind a signal sent before the bytes landed saw old bytes down to the read's own time, and mixed tiles. This supports reading the copy's writes to the barrier's CTA and its complete-tx there as performed in that CTA, so its `.cta` waiter synchronizes with them (T1475's reading, now with the engines as readers). The issuer's earlier weak stores were not carried: to global in nearly every read, to the receiver's shared memory under network contention (HW+), as PTX says (S:7240–7244).

**Files.**
- `outputs/run-test-{13.3,12.9,13.0,13.1,13.2,jit}.txt` (units `g`, `s`, `t`, `m`) and `outputs/run-test-r-*.txt` (unit `r`): one line per row (`summarize.py` sums them, `outputs/summary.txt`).
- `outputs/build.txt` and `outputs/build-r.txt` (nvcc lines and versions; `build.txt` also covers T1477), `outputs/gpu-*.txt` and `outputs/r-gpu-*.txt` (the board's device and the GPU's state at each start), `outputs/audit.txt` (`audit.py` over every kernel of the second build, all 45 per build).
- `outputs/pass2/`: the second pass, `run-test-{hnt,w,k16}-<build>.txt` and `run-test-k{8,4}-13.3.txt`, `summary.txt`, `audit.txt`, `build.txt`, `jitsass.txt`, `*gpu-*.txt`.
- `sass-excerpts.txt` (first pass), `sass-excerpts-pass2.txt`, `sha256.txt` (sources, outputs).

Raw outputs (binaries, full SASS, the JIT's PTX and cubins, the first pass) are in `<hw-outputs>/t1476/` on our B300 node (`SHA256SUMS`). Rerun: `run.sh build OUT; run.sh run OUT GPU 20000 2000 test gstmrw darh` (the first pass's plan with `w` and `hnt`), and with the size, flood and delay lists and a cluster size after them for larger clusters (about 1–5 minutes per build on a shared GPU).
