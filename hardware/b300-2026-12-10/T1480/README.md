# T1480 (B300): a release/acquire flag across two CTAs never left an overlapping load with a different starting address stale: HW0 cal.; the one-thread rows and the one-CTA message rows showed no stale byte either, their controls silent or absent: HW0 uncal.

**Question.** PTX preserves base causality order between two accesses "performed to the same address" ([S:7345–7354](../../../reference/ptx-isa-9.4.txt#L7345)), an address being where a location starts ([S:6819–6827](../../../reference/ptx-isa-9.4.txt#L6819)). D160 (`PPBase` in the [model](../../../Lachesis/Model/Model.lean)) orders two base-ordered accesses that share a byte whatever their starts. Does a B300 ever show the old value of an overlapping byte between two such accesses, in one thread or behind a release/acquire flag?

**Result.**

| Shape | Question rows: stale / checked | Control | Status |
|---|---|---|---|
| Two CTAs, payload and flag global, `.gpu` release/acquire | 0 / 545,587,200 per row and toolchain (4 rows × 3) | relaxed flag: 76–90% stale | **HW0 cal.** |
| One CTA, payload shared, flag global, `.cta` | 0 / 1,939,865,600 per row and toolchain (2 rows × 3) | relaxed flag: 0.018–0.022% stale, 0 with either half of the pair alone | HW0 cal., weak |
| One CTA, payload global (5 shapes), or payload and flag both shared (2 shapes) | 0 / 290,979,840 per row and toolchain | relaxed flag: 0 stale | HW0 uncal.: shows nothing |
| One thread: store–load, load–store, store–store | 0 / 130,940,928 per toolchain (432 rows × 6) | none | HW0 uncal. |

Only the first line is firm evidence for D160, and only for its shape: plain global `u32` and `u64` accesses, the `u32` at `x+4` inside the `u64` at `x`, across two SMs. B300 only; the H200 and the A100 have not run any of it.

## Two threads

**Program** ([message-probes.py](../../tests/overlap-order/message-probes.py), [message-harness.cpp](../../tests/overlap-order/message-harness.cpp)). The reader loads the old payload, so its L1 holds the line; writer and reader meet; the writer waits a random 0–2,047 cycles, stores the payload and then the flag; the reader polls the flag and loads the payload. Payload and flag are fresh 128-byte lines in each of 256 trials per lane and launch. `narrow_first` stores the `u32` at `x+4` and loads the `u64` at `x`, `wide_first` the reverse, `same_start` stores and loads the `u64`. Four flag rows alternate launch by launch in one process: `release_acquire` (the question), `relaxed` (the control), and each half alone. In the `_nodep` places no branch stands between the flag load and the payload load. Helper warps act on L1 and on the payload's line, by the plan's `lever`, whose meanings are in the generator's header.

Stale loads, cross-CTA, of 545,587,200 per row and toolchain (levers 0, 9 and 25 together; every place, pair and lever in [message-table.tsv](outputs/message-table.tsv) and `outputs/message-*.txt`):

| Place, pair | Flag | ptxas 12.9 | ptxas 13.3 | driver JIT |
|---|---|---:|---:|---:|
| `global_xcta`, narrow store first | release/acquire | 0 | 0 | 0 |
| | relaxed | 413,230,177 | 413,322,579 | 424,755,272 |
| | relaxed store, acquire load | 1,316,659 | 1,328,933 | 2,077,233 |
| | release store, relaxed load | 343,698,346 | 343,993,993 | 359,178,045 |
| `global_xcta`, wide store first | release/acquire | 0 | 0 | 0 |
| | relaxed | 412,480,481 | 412,566,069 | 424,559,542 |
| | relaxed store, acquire load | 1,349,338 | 1,347,722 | 2,138,508 |
| | release store, relaxed load | 343,303,889 | 343,672,591 | 359,099,889 |

`global_xcta_nodep` gives the same pattern (relaxed 90% stale, release/acquire 0), and so does `same_start`, where the order is PTX's under either reading. No row read a value that was neither old nor new, timed out, or found a nonzero payload before its trial.

**What the cross-CTA zero shows.** Each half of the pair is needed: without the acquire the reader hits its old L1 copy, without the release the flag overtakes the payload store. The second leak appears only under levers 9 and 25, where helper warps beside the writer store to other bytes of the payload's line and helpers beside the reader reread it (0 at lever 0). The release is more than a delay. In a build that times the writer (ptxas 13.3, [message-timed-13.3.txt](outputs/message-timed-13.3.txt), lever 9), about 42 million of 60,620,800 releases per row took at most 6,000 cycles, none leaving a stale read, while a spin in the release's place, the acquire kept, still left some:

| Spin between the two stores, in cycles | 500 | 1,500 | 3,000 | 6,000 | 12,000 | 24,000 |
|---|---:|---:|---:|---:|---:|---:|
| stale of 60,620,800, narrow store first | 46,907 | 22,572 | 10,847 | 1,351 | 23 | 0 |
| stale of 60,620,800, wide store first | 47,124 | 24,618 | 12,043 | 1,607 | 8 | 0 |

The untimed runs repeat this to 6,000 cycles on 12.9 (1,715 and 1,620 stale) and 13.3 (1,701 and 1,689). On the JIT the spin leaves 16,838, 2,746, 274 and then 0 at 6,000 cycles (narrow first), and its releases were not timed, so there the comparison is open.

**What it does not show.** The reader's first load of the old payload races with the writer's store by PTX's text: the two meet on a relaxed counter, which orders nothing. For the two distinct-start pairs that is a mixed-size race, in whose presence PTX's axioms "do not apply" ([S:7127–7128](../../../reference/ptx-isa-9.4.txt#L7127)). The zero is therefore evidence about the machine, not a check of a PTX guarantee.

**Within one CTA.** With the payload in shared memory and the flag global (`shared_cta_globalflag_nodep`), the relaxed control was stale in 343,257–424,209 of 1,939,865,600 loads, but a release alone or an acquire alone already gave 0, so the pair's zero says little. The same shape with a branch on the flag (`shared_cta_globalflag`) never fired its control, and with a `.gpu` flag (`_gpuscope_nodep`) it fired for 32 of 290,979,840 loads in three of six cells. With the payload global, or payload and flag both shared, no relaxed control ever fired, so those zeros show nothing.

**The first version's control was silent** ([probes.py](../../tests/overlap-order/probes.py)'s `mp_` rows; 9,472,000 loads per cross-CTA row and toolchain, 0 stale, control included: `outputs/first-version-{12.9,13.3,jit}.txt`). Two helper warps beside the reader stored to bytes 48–79 of the payload's own line (`STG.E.128.STRONG.SYS`), which evidently drops the reader's old L1 copy before the test. With only those two warps stopped, the control was stale in all 473,600 loads of both pairs, release/acquire in none (ptxas 13.3, 200 launches, `outputs/first-version-no-reader-flood-13.3.txt`); with the same stores added to the second version (levers 4 and 12), its control fell to 0 of 60,620,800. The `mp_` rows are superseded by the `message-*` files.

**SASS** ([message-sass.txt](message-sass.txt); [message-audit.py](../../tests/overlap-order/message-audit.py) finds the four accesses once each and in order in all 180 entries of each toolchain, and no fence or cache control in any relaxed row).
- Cross-CTA question: `STG.E; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; STG.E.STRONG.GPU`, against `LDG.E.STRONG.GPU; CCTL.IVALL` (waiting on that load)`; LDG.E`.
- Cross-CTA relaxed control: the same accesses with nothing between them but, outside `_nodep`, the poll's branch.
- Within one CTA: `MEMBAR.ALL.CTA` before the flag store and, after the flag load, a `NOP` that waits for it.

## One thread

**Program** (`probes.py`, [harness.cpp](../../tests/overlap-order/harness.cpp)). One thread issues a store and a load, a load and a store, or two stores, back to back, to global or its CTA's shared memory: `u32` at `x+4` with `u64` at `x`, or `v2.b32` at `x+8` with `v4.b32` at `x`, in both orders. The second address is an immediate offset or a register the launch supplies. Each access is plain, volatile or relaxed. Aligned power-of-two locations overlap with distinct starts only by containment (S:5607–5614). A load must return the thread's earlier store's bytes, or miss its later store's; after two stores memory must hold the later one's.

| Toolchain | Rows | Checked | Different | Missing | Setup errors | Unexpected bytes |
|---|---:|---:|---:|---:|---:|---:|
| each of ptxas 12.9, 13.0, 13.1, 13.2, 13.3 and the driver JIT | 432 | 130,940,928 | 0 | 0 | 0 | 0 |

That is 303,104 checks per row (148 CTAs × 32 lanes × 64 launches) and 785,645,568 in all ([one-thread.tsv](outputs/one-thread.tsv)). Nothing calibrates them: no row ever showed a mismatch, and nothing shows that both accesses were pending at once. Two further warps stored to the same line throughout, the kind of store that silenced the first version's control, so a stale L1 copy may have been dropped here too. In 431 of the 432 entries both instructions survive in order with no completion wait between them, in every toolchain; the plain shared `st.v4.b32 [x]; ld.v2.b32 [x+8]` with an immediate offset is forwarded by the compiler ([per-entry classes](sass-coverage.tsv), [excerpts](sass-excerpts.txt)).

**Visibility rows** (24 per toolchain, 0 errors; [visibility.tsv](outputs/visibility.tsv)). They time when another thread sees a store. From another SM, 4–2,910 of 151,552 stores per row were still unseen by a load started after the store's closing time stamp, at most 576 ns after it, and the first load to see the store finished 2.0–2.4 µs (median) after the opening stamp, polling included. In another warp of the CTA, shared stores were seen within 64–288 ns (median), at most 608 of 303,104 unseen one 32 ns clock step later. They calibrate neither the one-thread nor the message rows.

## Machine, files, reruns

One B300 SXM6 AC (148 SMs), driver 620.70.10, December 10, 2026 (EST), as backfill jobs on the agent board; the GPUs' other load was not recorded. First version: GPU 6, 00:39–00:47, ptxas 12.9.86, 13.0.88, 13.1.115, 13.2.78, 13.3.73 and the driver's JIT; its 13.3 rerun without the reader-side warps about 00:55. Second version: GPU 1, 00:57–01:05, ptxas 12.9.86, 13.3.73 and the JIT, seeds 202, 101 and 303; timed build seed 7.

- [sha256.txt](sha256.txt): the PTX and cubins that ran. [builds.tsv](builds.tsv): the first version's offline builds, `sm_90a` and `sm_80` included, which are built but not run.
- The repository's `message-probes.py` and `message-harness.cpp` are the run's files tidied: the PTX is the same but for its `.file` name, the machine code of both offline builds and of the timed one identical, the plan the same. The tidied harness compiles and has not run.
- The raw outputs, cubins and full disassembly stay on the B300 node's Lachesis scratch under `reset/ovrun/` (second version in `v2/`).
- Rerun, on one GPU taken through the board: `hardware/tests/overlap-order/message-run.sh build OUT sm_103a` (`--timed` for the timed build, with `VERSIONS=13.3`), `… jit OUT sm_103a`, `… run OUT sm_103a 13.3 101`. The one-thread and visibility rows: `run.sh` with the same verbs, `REPETITIONS=64 TIMEOUT_SECONDS=900 … run OUT sm_103a 13.3`. `sm_90a` (H200) and `sm_80` (A100) build.

**Litmus.** [narrow store, wide load](../../../litmus/memory/mp-narrow-store-wide-load-release-acquire-gpu.litmus) and its [relaxed twin](../../../litmus/memory/mp-narrow-store-wide-load-relaxed-gpu.litmus); [wide store, narrow load](../../../litmus/memory/mp-wide-store-narrow-load-release-acquire-gpu.litmus) and its [relaxed twin](../../../litmus/memory/mp-wide-store-narrow-load-relaxed-gpu.litmus); one thread's [narrow store, wide load](../../../litmus/memory/read-overlap-distinct-starts.litmus). All five pass ([evtchk.txt](evtchk.txt)).

**Earlier records.** T224 (B300 and A100) already had one ordered load with a different start: behind a `.gpu` release/acquire flag across SMs its reader loads bytes 0–3 (`u32` at `x`) and byte 6 (`u8` at `x+6`) of a `u64` payload while a `u16` store races on bytes 4–5: 0 violations in 1.6–1.9 × 10^8 checks per B300 row, 99% with a relaxed flag. A check counts either load, so its control does not say how often byte 6 alone was stale. T1480 adds the narrow store read wide, counts the distinct-start load by itself, and has no third writer. T1122 and T1155 test tearing under equal starts or footprints. [Atomicity index](../../index/atomicity.md)
