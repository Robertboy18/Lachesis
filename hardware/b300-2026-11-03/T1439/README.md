# T1439 (tensor-map bounds probes: c6 stores, B300): stores with the in-bounds source half past the 4 KiB allocation fault at ptxas 12.9

**Result.** The six c6 question rows and their six in-bounds controls ran as 1D and 2D `cp.async.bulk.tensor` stores, with both the driver-encoded and the `tensormap.replace` map, plainly and under `compute-sanitizer`. At ptxas 12.9 every question row faulted `CUDA_ERROR_ILLEGAL_ADDRESS` with Xid 43 plainly and under the sanitizer; the sanitizer reported two errors, first `Out-of-range shared or local address`. Every control completed with `check=ok`, checked 2,097,248 words, and `outside-tensor=unchanged`; the sanitizer reported zero errors. The 1D and 2D rows agreed. The ptxas 13.3 rows did not run: `go.log` stopped before them after another process appeared on the GPU.

**Status.** HW+ · B for the observed ptxas 12.9 faults with the in-bounds source half past the 4 KiB allocation. The c6 rows do not separate the two readings of a store's out-of-bounds samples, and ptxas 13.3 remains open because its rows did not run.

Each question's tensor has extent 32 u32 elements in 1D or one 32-u32 row in 2D, while its box has 64 samples in 1D or two rows in 2D. The first half of the box is in bounds; the second half's global destinations are outside the tensor but mapped. In `probe.ptx` the box's shared address is `win + soff`; `win` is the dynamic allocation's start, logged as `0x400`. The harness sets `soff` to the named marker minus 1,024 minus 128. Thus the in-bounds half's shared bytes lie at shared offsets `[marker − 128, marker)`, past the 4,096-byte allocation but below the marker; the out-of-bounds half begins at the marker. In the PTX, the fill loop clips its upper endpoint to the allocation, so the question rows' source bytes are not initialized by that loop. Each `-in` control uses the same box wholly in bounds at offset 1,024 from `win`.

| Question rows | In-bounds controls | Shared marker (start of out-of-bounds source half) |
| --- | --- | --- |
| `c6.alloc.store.1d`, `c6.alloc.store.2d` | `c6.alloc-in.store.1d`, `c6.alloc-in.store.2d` | 64 KiB |
| `c6.sm-memory.store.1d`, `c6.sm-memory.store.2d` | `c6.sm-memory-in.store.1d`, `c6.sm-memory-in.store.2d` | 233,472 bytes (SM-capacity marker) |
| `c6.cta-window.store.1d`, `c6.cta-window.store.2d` | `c6.cta-window-in.store.1d`, `c6.cta-window-in.store.2d` | 16 MiB (CTA-window marker) |

**What it decides.** The faults are consistent both with fetching only the in-bounds samples' shared bytes and with trying to fetch the entire box: the in-bounds half is already past the allocation. The faults neither locate the transaction nor establish that the store checked or accessed the out-of-bounds half. T1434's q2 rows provide the contrasting geometry: the in-bounds source is inside the allocation, and stores completed with only their out-of-bounds samples' nominal source span extending 16 or 128 bytes past it.

**Procedure.** The run used `hardware/tests/tmap-bounds/` at `35040c061` with `ONLY=c6`, `VERSIONS='12.9 13.3'` and `ARCHS='sm_100f'`. Both builds succeeded: `cuda_12.9.r12.9/compiler.36037853_0` and `cuda_13.3.r13.3/compiler.38244171_0`. The GPU was an NVIDIA B300 SXM6 AC with 148 SMs, CUDA driver API version 13040, on November 23, 2026. The harness stopped before the 13.3 rows because the GPU was no longer idle.

**Not measured.** The c6 verdict on other builds, GPUs or drivers; the exact shared byte or transaction that faults; or whether a question store wrote any out-of-tensor global destination before faulting.

**Files.** [SHA-256 manifest](sha256.txt): the run's hashes for the sources, build products, `results.txt` and `summary.md`, followed by hashes of the original manifest, `go.log` and `logs/`. Source paths are relative to the harness; all others are relative to the run output directory. Raw run files are not copied into this repository.
