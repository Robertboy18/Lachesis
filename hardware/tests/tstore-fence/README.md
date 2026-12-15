# Tensor bulk store after a CTA handoff on B300

The question is whether a `cp.async.bulk.tensor.2d.global.shared::cta.bulk_group` reads another lane's ordinary `st.shared` across a CTA barrier. R36 px3 tested the writer's fence before the barrier and px4 tested the issuer's fence after it. R36 used `cp.async.bulk.global.shared::cta`, a counted barrier and different warps. This probe uses the tensor form from `Lachesis.C12Bar.ptx` at `d344a13c7`. [C12Bar](../../../Lachesis/Tests/Fault.lean#L625) · [R36 record](../../index/proxies-writes.md)

## Run

From the repository root on the B300 host, set `CUDA_VISIBLE_DEVICES` to the allocated B300's index or UUID and use a new output directory. For device 0 the command is

```sh
CUDA_VISIBLE_DEVICES=0 OUT=/tmp/tstore-fence-b300 hardware/tests/tstore-fence/run.sh
```

The defaults are `LAUNCHES=1024` and `CTAS=296` per row, or 4,849,664 checked bytes per row and build. Set `CTAS=1` to use C12Bar's single-CTA grid. CUDA defaults to `/usr/local/cuda-12.9` and `/usr/local/cuda-13.3`. Set `CUDA_ROOT_12_9` or `CUDA_ROOT_13_3` for other paths. The 13.3 toolkit supplies the host headers, Driver API linker stub and `cuobjdump`. The script tries both offline compilers on PTX 8.8 targeting `sm_103a` and runs the driver JIT from the same PTX. It records a 12.9 rejection in `ptxas-12.9.build`. Each build has its own results, cubin, SASS and site report. The JIT listing is from the image returned by `cuLinkComplete` and loaded by the harness. The common driver watchdog caps each launch at four seconds and `RUN_TIMEOUT` defaults to 1200 seconds per build.

```sh
ASSEMBLE_ONLY=1 OUT=/tmp/tstore-fence-asm hardware/tests/tstore-fence/run.sh
OUT=/tmp/tstore-fence-cpu LAUNCHES=600 CTAS=5 hardware/tests/tstore-fence/run.sh --cpu-dry-run
```

The first command assembles and disassembles offline without a GPU. The CPU command needs a C++17 compiler, Python 3 and GNU `timeout`. It exercises all 65 rows, launch and CTA patterns, word packing, byte and cycle counting, calibration and grading with synthetic readback. It reports `synthetic=1` and requires no CUDA installation.

## What runs

Each CTA initializes its own 128-byte-aligned, 16-byte shared tile to zero and publishes it to the async proxy before the measured stores. Quiet rows use `bar.sync 1` to finish that setup, except the single-lane rows, which need no barrier. The writer then does four ordinary `st.shared.u32` with a fresh 16-byte pattern. The issuer uses the parameter tensor map, `cp.async.bulk.commit_group` and the full `cp.async.bulk.wait_group 0`. The host uses the tiled UINT32 map from tmap-bounds with dimensions `{4, CTAS}`, byte stride 16, box `{4, 1}`, unit element strides, no swizzle and coordinate `{0, ctaid.x}`. The output slots are disjoint. [Common driver](../common/driver.hpp) · [Tensor-map setup](../tmap-bounds/harness.cpp)

- `adjacent_*` uses the actual C12Bar lane assignments, writer 0 and issuer 1 in one warp, with thread 2 issuing the third-lane fence. The launch has 2 threads, or 3 for that placement. These rows cannot distinguish writer, issuer and third-lane effects if the fence acts per warp.
- `cross_quiet_*` uses writer 32, issuer 0 and third thread 64, each in its own warp, in a 96-thread CTA. Both quiet geometries use the uncounted C12 `bar.sync 0` after the four measured stores.
- `cross_shared_*` and `cross_global_*` keep those three warps on the handoff path. Five helper warps issue a warm-up burst, arrive at setup barrier 1 and continue issuing bounded stores while warps 0–2 take `barrier.cta.sync 0, 96`. The pressure stores target separate scratch space. The shared addresses give R36's 32-way bank conflicts with a separate region per warp. The global variant streams 64 disjoint 16-byte stores per helper lane into a 256 KiB per-CTA slice.
- The fixed `*_spin_128` through `*_spin_1024` rows under each flood substitute clock spins at the writer-before or issuer-after site. These rows show whether a stale window survives that spin setting.
- `single_unfenced` and `single_fenced` use one thread for the four stores and the tensor store. Both omit the barrier.

The harness enqueues the global `0xff` prefill, kernel and host readback on the same blocking stream. It counts after completion. The four new words encode the launch, and the writer adds two base-64 digits of `%ctaid.x` to each word. Every word distinguishes the CTAs within a launch, and every byte differs from zero, `0xff` and that CTA's corresponding byte in the previous launch. R36's unconditional mismatch count becomes `wrong_bytes`. Its breakdown is `stale_bytes` for the shared tile's initial zeros, `untouched_bytes` for the destination sentinel and `other_bytes` for all other mismatches, including foreign CTA values. Each row prints launches and bytes checked, with `bytes_checked = launches × CTAS × 16`.

## Timing controls

The writer-before, issuer-after and single-lane fenced placements each have a `*_timed` twin and a `*_matched_spin` row in their own geometry and flood. The two rows use the same clock sites, a trailing `fence.acquire.cta` intended as a scoreboard wait, and a volatile load and branch on a separate shared word before the stop clock. The measured interval includes that trailing instrumentation and bounds the proxy fence only when the compiled path waits for its completion. In every issuer-after spin and its timed fenced twin, a volatile load and branch on the separate word after barrier 0 also gate the start clock. This is the T987 release gate. The tile is accessed only by the measured stores and the tensor copy after setup. [R36 timing](../../index/proxies-writes.md) · [T987 timer gate](../../index/writing-tests-harness.md) · [T1171 scoreboard gap](../../index/writing-tests-controls.md)

The timed lane stores `stop − start` to a u64 output indexed by CTA. The harness requires a nonzero sample from each CTA and reports the sample count, minimum and maximum. For each build it gives the matching spin the maximum interval measured for its timed fence in that variant. The spin also writes its measured interval. `stale_bytes_at_budget` counts stale bytes only in CTA samples that lasted at least that long. A long outlier in the fence can exhaust the stale window, in which case the comparison is inconclusive.

## Calibration and verdicts

Each `*_cal_stale` makes the issuer copy and fully wait **before** the common handoff barrier, then lets the writer issue the fresh stores. Every byte must be stale prefill. `single_cal_clean` has one lane write, fence, spin for 4096 cycles and issue the copy. It must show zero mismatches. A build's run decides nothing if any calibration fails or is missing. A sentinel or an unexpected value requires diagnosis before interpreting that row. The early control calibrates detection. Stale bytes in the matching post-barrier unfenced row demonstrate that the hardware exposed a stale window after the handoff.

| Placement | C12Bar verdict | Interpretation in a calibrated, SASS-verified run |
| --- | --- | --- |
| `unfenced` | Race | Stale confirms a stale handoff is possible. Zero is consistent with the race verdict. |
| `writer_before` | Clean | Stale refutes the clean verdict for this shape. Zero is consistent. |
| `issuer_after` | Clean | Stale refutes the clean verdict for this shape, which tests the reading by analogy in PTX S:27081–27096 and S:7343–7356. Zero is consistent. |
| `writer_after` | Race | Stale confirms a stale handoff is possible. Zero is consistent with the race verdict. |
| `issuer_before` | Race | Stale confirms a stale handoff is possible. Zero is consistent with the race verdict. |
| `third_after` | Race | Stale confirms a stale handoff is possible. Zero is consistent with the race verdict. |
| `single_unfenced` | Race | Stale confirms a stale copy is possible on one lane. Zero is consistent with the race verdict. |
| `single_fenced` | Clean | Stale refutes the clean verdict for this shape. Zero is consistent. |

For each clean placement, `grade=beyond_delay_candidate` requires passing calibrations and data checks, zero stale bytes in both the original and timed fenced rows, stale bytes in the plain unfenced row from the same build and variant, and stale bytes at or above the timed fence bound in the matching spin. A candidate supports ordering beyond delay only after the lane, waits and clock boundaries pass SASS review. Forced-stale controls establish detection and cannot substitute for the same-variant unfenced result. A clean unfenced row, a spin with no stale bytes at the bound, or an unverified timing path leaves the fence's zero inconclusive. A stale byte in an original clean placement can refute that verdict independently of the timing comparison.

## SASS acceptance

Use each `*.sites` report to locate instructions and each `*.sass` for the full control flow and scheduling words. The script checks the presence and listing order of recognizable sites. Resolve any `review` row by following its branches and predicates. Check effective lane guards and waits even when the listing order matches.

1. Check that the prefill stores and their fence precede setup and the fresh tile writes, and that the flood path reaches setup with an arrive and continues to issue shared or global stores. In quiet and flooded handoffs, confirm barrier 0 lies between the fresh tile stores and the tensor store. The forced-stale rows must have the tensor store and full wait before barrier 0 and the fresh tile stores after it.
2. Follow `SR_TID.X` through the compares, predicates, branches and warp masks to the full fence lowering. Match the effective thread IDs to `expected_prefill_fence_tid` and `expected_probe_fence_tid` in `*.sites`. Confirm the second fence lies on the named side of barrier 0, or between the fresh stores and tensor store for the one-lane row. R36 lowered the proxy fence to `MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S`. The unfenced and spin rows should have only the setup proxy fence.
3. Confirm one issuer's `UTMASTG.2D` with the full group wait, usually `DEPBAR.LE` on B300. In every issuer spin and its timed fenced twin, trace barrier 0 through the separate-word `LDS`, the predicate consuming its result and the branch to the start clock. For the timed fenced rows, confirm the start clock is before both fence instructions and the stop clock follows a wait on the view fence's completion. The write-scoreboard field of the second SASS word `h` is `(h >> 46) & 7` and the wait mask is `(h >> 52) & 63`. Trace that dependency on the executed path through the acquire wait and clock gate. A stop clock listed after the fence can still issue early if the path waits on neither the fence scoreboard nor an instruction that consumes it.
4. Check that the matching spin loops for the supplied budget and has comparable clock gates, trailing wait and dispatch dependencies. Confirm the clock window is anchored after the fresh stores on the writer path, or after the handoff on the issuer path, and ends before the writer reaches barrier 0 or the issuer issues the copy. Inspect added waits on the unfenced and spin paths and the placement of the timing store. If compiler scheduling supplies the tested ordering, scope the result to that compiled sequence. A missing or unexplained site leaves the row unverified.
