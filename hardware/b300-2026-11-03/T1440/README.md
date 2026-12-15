# T1440 (tensor-map bounds probes: c7 stores, B300): 256 × 16 stores complete with out-of-bounds rows' nominal shared-source span extending 15 KiB past the 4 KiB allocation

**Result.** The 256 × 16 question and inside control completed with `check=ok` on both ptxas 12.9 and 13.3, with driver-encoded and `tensormap.replace` maps, plain and under `compute-sanitizer`. The question checked 2,097,424 words; the control checked 2,101,280. The sanitizer reported zero errors in both. The calibration faulted `CUDA_ERROR_ILLEGAL_ADDRESS` with Xid 43 in all those configurations; the sanitizer reported two errors, first `Out-of-range shared or local address`.

**Status.** HW+ · B for the calibrated 256 × 16 completion and the calibration fault. The 256 × 256 question completed with the device-built map, but neither 256 × 256 inside control ran: inc. for the boundary inference at that size.

**Geometry.** One warp in one CTA issues one 2D u32 `cp.async.bulk.tensor` tile store and waits for the group in full. Each question has a 256-element-wide tensor one row deep, 1,024-byte row stride, and a box at `(0, 0)` with the same width. Both questions start at offset 3,072 of the 4,096-byte dynamic shared allocation. The in-bounds row fits exactly at the end; the remaining rows have mapped global addresses outside the tensor and a nominal shared-source span extending 15 KiB (256 × 16) or 255 KiB (256 × 256) past the allocation.

On completed questions, the harness checks the completion flag and the final values of the global destination row, the other words in the three mapped test regions, and the 256 in-allocation shared source words plus 16 leading guard words. It checks that the reported shared base did not move and the reported aggregate shared size equals the window start plus 4,096 bytes; an end mismatch would append `end-not-exact` to the verdict.

| Row (`.store.2d`) | Shared source and extents | Driver map, both builds | Device-built map, both builds |
| --- | --- | --- | --- |
| `c7.256x16` | One in-bounds row at the end of 4 KiB; 15 out-of-bounds rows follow | complete, `check=ok` | complete, `check=ok` |
| `c7.256x16-inside` | All rows in bounds in an 18,432-byte allocation, offset 1,024 | complete, `check=ok` | complete, `check=ok` |
| `c7.in` | Same shared source, allocation and box as the 256 × 16 question, all 16 rows in bounds | `ILLEGAL_ADDRESS` | `ILLEGAL_ADDRESS` |
| `c7.256x256` | One in-bounds row at the end of 4 KiB; 255 out-of-bounds rows follow | `INVALID_VALUE` at `cuTensorMapEncodeTiled` | complete, `check=ok`, 2,097,424 words; sanitizer zero errors |
| `c7.256x256-inside` | All rows in bounds, requested allocation 264,192 bytes, offset 1,024 | `INVALID_VALUE` at `cuTensorMapEncodeTiled` | `INVALID_VALUE` at shared-memory opt-in; sanitizer reports a limit of 232,448 bytes |

**What it decides.** Unlike [T1439](../T1439/README.md), the 256 × 16 question keeps the in-bounds source inside the allocation. Its completion contradicts a rule that faults whenever any part of the nominal shared-source span is past the allocation, regardless of tensor bounds. The calibration faults with all 16 rows in tensor bounds at the same source, while the inside control completes with all 16 rows' source bytes inside the allocation. This extends T1434's 1D results at 16 and 128 bytes to this 2D geometry; it does not observe physical reads or over-fetch that would not fault. The 256 × 256 device-built completion is an observation at that geometry, not a passing calibrated comparison: its inside control was rejected before launch, and `c7.in` uses the 256 × 16 box.

**Procedure.** The run used `hardware/tests/tmap-bounds/` at `70dbc6bdb` with `ONLY=c7`, `VERSIONS='12.9 13.3'` and `ARCHS='sm_100f'`. Both builds succeeded: `cuda_12.9.r12.9/compiler.36037853_0` and `cuda_13.3.r13.3/compiler.38244171_0`. The GPU was an NVIDIA B300 SXM6 AC with 148 SMs, CUDA driver API version 13040, on November 23, 2026.

**Files.** [SHA-256 manifest](sha256.txt): the run's hashes for the sources, build products, `results.txt` and `summary.md`, followed by hashes of the original manifest, `go.log` and `logs/`. Source paths are relative to the harness; all others are relative to the run output directory. Raw run files are not copied into this repository.
