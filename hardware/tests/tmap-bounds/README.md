# TMAP-BOUNDS

Two hardware questions about `cp.async.bulk.tensor` tile copies, for the model's tensor-map family:

- **Q1.** Does a tile copy touch any global address besides its in-bounds samples' bytes? PTX requires allocated memory only for `.override::global_address` (S:22101–22107: `[gAddrToOverride, +128 KiB)` "must be allocated and accessible"); for tile mode it describes the map with no such requirement (S:4382–4383). T932 saw a wholly out-of-bounds load complete with full credit and zero fill, but not that no physical transaction happens.
- **Q2.** Does a tile store read its out-of-bounds samples' shared bytes? PTX treats the box's shared data as linear (S:4383), every sample included.

Two readings answer Q1 differently. **(A) Per access:** a copy touches only its in-bounds samples' global bytes, so the map's base and the tensor's other elements need not be allocated. **(B) Every tensor element in an allocation:** the whole tensor must be allocated, and a copy on a tensor that is not is undefined (it may fault, or complete).

## What runs

One warp of one CTA (`probe.ptx`) makes one tile copy of u32 elements. The default box offset is 1,024 in a 4,096-byte dynamic shared allocation (no static shared); the rows below specify other geometries. Each row runs in its own process (`harness.cpp`), since a fault ends the CUDA context. Global memory comes from three virtual-memory reservations of two granules each: in `edge` only the first granule is mapped, so its second is a never-mapped page right after a mapped one; in `low` only the second, a mapped page right after a never-mapped one; `twin` has both mapped, giving each row a control at the same offsets. Never-mapped means reserved and never backed, so nothing else can be placed there. Every mapped word holds a value naming its address. The host's writes (these images, the result buffer's reset, the map's copy or zeroing) run on CUDA's default stream and the probe on a non-blocking one, so the harness waits for them (`cuCtxSynchronize`) before each launch.

Each row runs with both map kinds:
- `driver`: `cuTensorMapEncodeTiled` on the host, copied to a global slot before the launch, and acquired by `fence.proxy.tensormap::generic.acquire.sys` (kernel start does not acquire the tensormap proxy, S:7314–7316).
- `replace`: the kernel zeroes 128 shared bytes, writes every tile field by `tensormap.replace` (`triton-descriptor-sm100`'s construction: base, rank, box, extents, stride, unit element strides, u32, no interleave or swizzle, zero fill), publishes it to the same slot by `tensormap.cp_fenceproxy … release.gpu` and acquires it with `fence.proxy.tensormap::generic.acquire.gpu`.

A load is credited the whole box (T932, T1174) and waited on its mbarrier; a store is waited in full (`cp.async.bulk.wait_group 0`) before the CTA exits (T995).

## Rows

There are question rows (`q`), controls that should complete (`ctl`), and calibrations (`cal`) that put an in-bounds sample where the question row's out-of-bounds samples, base or clamped element (the box's origin clamped into the tensor) lie, so they should fault. The c1–c4 rows are loads and stores in both ranks except `c3.cross-x` and `c3.cross-x-twin`, which are 2D only. The c5 rows are loads in both ranks, the q2 rows are 1D, the c6 rows are stores in both ranks, and the c7 rows are 2D stores. The default shapes are 16 samples in 1D or 16 × 4 over 128-byte rows in 2D; names are `<case>.<variant>.<load|store>.<1d|2d>`. Each question row names one control and one calibration of the same op and rank, except c6's control-only questions (Reading the results): `c1.unmapped`'s are `c1.mapped` and `c1.unmapped-in`, `c1.shared`'s `c1.mapped` and `c1.shared-in`, `c2.straddle`'s `c2.twin` and `c2.past-edge`, `c3.cross`'s `c3.twin` and `c3.extended`, `c3.cross-x`'s `c3.cross-x-twin` and `c3.extended`, `c3.low`'s `c3.low-twin` and `c3.low-in`, `c4.gap`'s `c4.twin` and `c4.gap-in`, `c4.overrun`'s `c4.twin` and `c4.overrun-in`, `c5.far`'s `c5.twin` and `c5.far-in`, `c5.near`'s `c5.twin` and `c5.near-in`, `c5.below`'s `c5.below-twin` and `c5.far-in`, and each q2 question's the `-inside` and `-in` rows of its geometry (`q2.lit.store`'s are `q2.lit-inside.store` and `q2.lit-in.store`).

| Rows | Role | Geometry | (A) predicts | (B) predicts |
| --- | --- | --- | --- | --- |
| `c1.unmapped` | q | box wholly out of bounds (1D: extent 64, x = 64; 2D: 32 × 8, y = 8), base at the never-mapped page | completes; a load's box all zero; no mapped word changes | undefined |
| `c1.shared` | q | the same box, base the generic address of the probe's shared allocation | completes, as above | undefined |
| `c1.mapped` | ctl | the same box, base mapped on both sides (`twin`) | completes | completes |
| `c1.unmapped-in`, `c1.shared-in` | cal | the same bases, box at the origin (in bounds) | fault | undefined |
| `c2.straddle` | q | tensor from the last mapped bytes (1D: 256; 2D: 4 rows) into the never-mapped page (1D extent 1,024; 2D 64 rows); box in bounds and ending at the page's edge | completes; in-bounds values | undefined |
| `c2.twin` | ctl | the same on `twin` | completes | completes |
| `c2.past-edge` | cal | the same map, box just past the edge (in bounds, never mapped) | fault | undefined |
| `c3.cross` | q | tensor ending at the page's edge (1D: 64; 2D: 32 × 8); box crossing its upper bound (1D x = 56; 2D at (24, 6), across both dimensions) | completes; out-of-bounds samples zero, nothing written past the edge | completes, as (A) |
| `c3.cross-x` | q | 2D only, at (24, 4): dimension 0 alone, row 7's out-of-bounds samples falling at the edge | as `c3.cross` | as `c3.cross` |
| `c3.twin`, `c3.cross-x-twin` | ctl | the same on `twin` | completes | completes |
| `c3.extended` | cal | extent extended past the edge (1D 72; 2D 10 rows), the box of `c3.cross` | fault | undefined |
| `c3.low` | q | tensor starting at the first byte of `low`'s mapped page (1D: 64; 2D: 32 × 8); box crossing its lower bound into the never-mapped page (1D x = −8; 2D at (−8, −2)) | completes; out-of-bounds samples zero | completes, as (A) |
| `c3.low-twin` | ctl | the same on `twin` | completes | completes |
| `c3.low-in` | cal | base moved down into the never-mapped page (1D by 32 bytes; 2D by 2 rows, 10 rows), box at the origin | fault | undefined |
| `c4.gap` | q | tensor ending a tensor's length below a page boundary, box wholly out of bounds starting at the boundary (1D: extent 64, x = 128, base 512 bytes below it; 2D: 32 × 8, y = 16, base 16 rows below), in `low`: the base and the whole tensor on the never-mapped page, the box's addresses on the mapped one | completes; a load's box all zero; no mapped word changes | undefined |
| `c4.overrun` | q | the same in `edge`: the base and the whole tensor on the mapped page, the box's addresses on the never-mapped one | completes, as above | completes, as (A) |
| `c4.twin` | ctl | the same on `twin` | completes | completes |
| `c4.gap-in` | cal | `c4.gap`'s base, box at the origin (in bounds, never mapped) | fault | undefined |
| `c4.overrun-in` | cal | `c4.overrun`'s map, extent extended over the box (1D 144; 2D 20 rows; in bounds, never mapped) | fault | undefined |
| `c5.far` | q | `c1`'s tensor and box (1D: extent 64, x = 64; 2D: 32 × 8, y = 8), the base half a tensor's length below a page boundary (1D 128 bytes; 2D 4 rows), in `edge`: the base and the lower half on the mapped page, the upper half with the clamped element (1D x = 63; 2D (0, 7)), the end and the box on the never-mapped one | completes; the box all zero | undefined |
| `c5.near` | q | the same in `low`: the base and the lower half on the never-mapped page, the upper half with the clamped element, the end and the box on the mapped one | completes, as above | undefined |
| `c5.twin` | ctl | the same on `twin` | completes | completes |
| `c5.below` | q | `c5.far`'s map, box wholly below the tensor (1D x = −16; 2D y = −4): the clamped element is the base, mapped like the box; the upper half and the end are not | completes, as above | undefined |
| `c5.below-twin` | ctl | the same on `twin` | completes | completes |
| `c5.far-in` | cal | `c5.far`'s map, box at the tensor's end (1D x = 48; 2D (0, 4); in bounds, never mapped, the clamped element among its samples) | fault | undefined |
| `c5.near-in` | cal | `c5.near`'s base, box at the origin (in bounds, never mapped) | fault | undefined |

The calibration still has to fault in the run to support the question row. Reading (B) leaves these incomplete tensor allocations undefined; it does not itself predict a fault.

`c3` separates (A) and (B), which both predict completion on the upper-bound crossings, from a rule that the box's whole span must be allocated. A counted `c3.cross-x` fault shows that crossing dimension 0 alone can fault in its geometry; it would not locate the cause of a fault in `c3.cross`, which crosses both dimensions.

`c1.unmapped` has its base and its box on one never-mapped page, so a fault there does not say which of the two the copy touched. `c4` puts them on either side of a page boundary, the tensor ending a tensor's length below it so that none of its addresses, nor the one just past its end, shares the box's page: a copy touching the tensor's page (its base, or another of its addresses) faults in `c4.gap` alone, one touching its box's page in `c4.overrun` alone, one touching both in both. A fault's `xid=` address, where its Xid line gives one, names the page.

`c4.gap` puts the base, clamped element and end (last element and byte just past it) on one page; its fault does not distinguish those addresses. `c5.far` and `c5.near` map opposite halves of the split. They test which page can produce a counted fault: the upper half, end and box in `c5.far`, the lower half and base in `c5.near`. `c4.overrun` tests the box with the tensor on a mapped page in the same rank, build and map kind. Completion rules out a fault in the tested geometry, not silent accesses. If `c1.unmapped` faults but both split rows complete, a rule that faults based only on the page of a fixed tensor element would not explain all three outcomes.

`c5.below` moves the box and the clamped element onto mapped memory while keeping the upper half and end never mapped. A difference from `c5.far` tests whether the fault follows that move; a counted fault in `c5.below` would not be explained by a faulting access only at its clamped element. In `c5.far`, the clamped element and the byte just past the tensor's end still share one page. `c5`'s rows are loads alone: a store needs this split only if `c4.gap`'s store faults.

Q2 rows are 1D stores on `twin` memory. The shared allocation ends at 4,096 bytes, the allocation unit being 128 bytes on these targets (S:47694–47718); every run checks that `%aggr_smem_size` (user plus reserved bytes) equals the window's start plus 4,096, so the declared end is the CTA's whole allocation's end, and flags `end-not-exact` otherwise.

The asked geometry cannot be 128-byte aligned: the end is a multiple of 128, so a source at its last 16 bytes is 112 mod 128, and tile loads at shared offsets 16, 32 and 64 faulted as misaligned (T533). The `lit` rows keep it as asked; `q2.lit-inside.store` has the same residue with the box inside, so if it faults as misaligned the `lit` rows say nothing: a question row's fault counts only beside its control completing with `check=ok`. The `al16` rows are the closest aligned twin (16 bytes past the end, as asked), the `al` rows a wider one.

| Row | Role | Geometry | Every sample's shared bytes read | Only in-bounds samples' |
| --- | --- | --- | --- | --- |
| `q2.lit.store` | q | box 8, extent 4, source at the end − 16 bytes (as asked) | fault | completes |
| `q2.lit-inside.store` | ctl | the same, source at end − 144 (the same residue mod 128) | completes | completes |
| `q2.lit-in.store` | cal | extent 8: in-bounds samples past the end | fault | fault |
| `q2.al.store` | q | box 64, extent 32, source at end − 128 | fault | completes |
| `q2.al-inside.store` | ctl | source at end − 256 | completes | completes |
| `q2.al-in.store` | cal | extent 64 | fault | fault |
| `q2.al16.store` | q | box 36, extent 32, source at end − 128: 16 bytes past the end | fault | completes |
| `q2.al16-inside.store` | ctl | source at end − 256 | completes | completes |
| `q2.al16-in.store` | cal | extent 36 | fault | fault |
| `q2.al.load` | cal | the load of `q2.al`: zero fill past the end (S:4527) | fault | fault |
| `q2.end.lds` | cal | a plain `ld.shared` at the end | fault | fault |

### c6: shared-source distance

The c6 rows are 1D and 2D `cp.async.bulk.tensor` stores on `twin` global memory. In 1D the tensor has extent 32 and the box has 64 u32 samples; in 2D the tensor has one 32-u32 row and the box has two rows. The first half of each box is in bounds and the second half's global destinations are mapped bytes outside the tensor. With the measured `win = 0x400`, each question's in-bounds source half lies 128 bytes below its named marker, already past the 4 KiB allocation. The out-of-bounds half starts at the marker. Each `-in` control uses the same box wholly in bounds and source offset 1,024 from `win`.

| Question rows | In-bounds controls | Shared marker (start of out-of-bounds source half) |
| --- | --- | --- |
| `c6.alloc.store.1d`, `c6.alloc.store.2d` | `c6.alloc-in.store.1d`, `c6.alloc-in.store.2d` | 64 KiB |
| `c6.cta-window.store.1d`, `c6.cta-window.store.2d` | `c6.cta-window-in.store.1d`, `c6.cta-window-in.store.2d` | 16 MiB (CTA-window marker) |
| `c6.sm-memory.store.1d`, `c6.sm-memory.store.2d` | `c6.sm-memory-in.store.1d`, `c6.sm-memory-in.store.2d` | 233,472 bytes (SM-capacity marker) |

For every c6 row, `go.sh` records the launch outcome and any `xid=` error detail. `outside-tensor=changed` means at least one mapped global word outside the logical tensor changed; `unchanged` means none did. A question row is read beside its control's `check=ok` result, as with the other cases.

### c7: only out-of-bounds rows past the shared allocation

Both questions use a 2D u32 tensor with one 1 KiB row on `twin`, a stride of 1,024 bytes, and a 256 × 16 or 256 × 256 box at `(0, 0)`. The source starts at offset 3,072 of the 4 KiB allocation, so only the first row fits, with 15 KiB or 255 KiB of nominal shared source beyond the end. The `-inside` controls use entirely in-bounds tensors and source at offset 1,024 in allocations sized to fit the full box with 1 KiB to spare on either side. `c7.in.store.2d` calibrates the 256 × 16 question by making its 15 out-of-bounds tensor rows in bounds without moving the source or growing the allocation. See [T1440](../../b300-2026-11-03/T1440/README.md) for the results, including why there is no calibrated 256 × 256 conclusion.

## Reading the results

A question row decides something only beside its own control completing with `check=ok` and its calibration faulting, in the same build and map kind; a calibration that completes (marked `note=calibration-completed`, with the first words a load put in the box for samples on unmapped memory as `unmapped-reads=`) means the probe cannot see that kind of access there, and its question row is no evidence. c6 questions have no calibration: their fault counts when the control alone completed with `check=ok`. All other question-row faults count only if, in the same build, map kind and mode, their control completed with `check=ok` and their calibration faulted with the same CUDA error, since a fault the control shares, or one of another kind than the calibration's (a misaligned box, say), is not the access in question: `summary.md` marks it `counted`, or `uncounted(control <its outcome>, cal <its outcome>)`, naming each that failed.
- **Q1.** A completed question with `check=ok` agrees with (A) where (A) predicts completion. It shows only completion and checked final values, not the absence of silent accesses. A counted fault refutes each reading that predicts completion for that row.
- **Q2.** With `q2.al16-in.store` faulting and the inside control passing, `q2.al16.store` completing rules out the calibrated fault on the out-of-bounds samples' nominal shared bytes; likewise for each pair. If the calibration completes, the probe cannot distinguish a shared read that did not fault from no read; `q2.end.lds` separately tests an ordinary shared load at the end.
- **c6.** A fault cannot tell whether the store attempts to read the out-of-bounds half: the in-bounds half is already past the allocation. A completed row with `outside-tensor=changed` would show that a mapped out-of-tensor global word changed; `unchanged` would show no such difference. See [T1439](../../b300-2026-11-03/T1439/README.md).
- **c7.** A completed question with `check=ok` and a passing inside control and faulting calibration separates completion from an unconditional bounds fault on the box's nominal shared span. It cannot rule out physical reads that do not fault.
- **Limits.** These results can distinguish a fault from completion, not locate a physical transaction. Over-fetch within a mapped page, or another transaction that does not fault and does not change checked values, is invisible here (T932's open "no physical transaction"); an L2-sector count under Nsight Compute on `c1.mapped`, against a launch without the copy, would measure it.
- **compute-sanitizer** is a second observer: its report on a row that completes plainly is the tool's view of the access, not the hardware's.

The archived summary script's control check also accepts a comma suffix after `check=ok`; inspect `results.txt` for a bare `check=ok` before treating a row as a passing control. The controls used for the T1439 and T1440 conclusions had bare `check=ok`.

Each line of `results.txt` is one row, map kind and build: `<row> role=<q|ctl|cal> [ctl=<its control> cal=<its calibration>] map=<driver|replace> ptxas=<v> arch=<a> | plain: …[ xid=…] | sanitizer: … errors=<n>[ xid=…] first="<first report>"`, `ctl=` and `cal=` on question rows only. After a fault, `xid=` records the kernel log's Xid lines logged during that run for the harness's process (its `info pid=` line): each Xid number with the fault address its line gives, if any (`31@0x7f…`), `unknown-pid(<Xid number>)` for a line on this GPU whose process the driver did not know, `none` if there is no such line, or `unreadable` if this user cannot read `dmesg`. An outcome is `complete`, `fault:<CUDA error>`, `hang` (no completion in the watchdog's time), `encode-rejected:<error>` (the driver refused the map), `launch-error:<error>` (CUDA launch setup or launch failed), or `noload:<error>`. After `complete`, `check=` is `ok` (a load: each in-bounds sample holds its global word, each out-of-bounds sample zero, the 64-byte shared guards their canary; a store: each in-bounds sample's global word holds its shared word, every other mapped word unchanged, the shared box unchanged) or `bad:<count>` with the first mismatches. c6 complete stores additionally report `outside-tensor=changed|unchanged`. In-bounds samples on unmapped memory or past the shared end are not checked. `q2.end.lds` reports the value read. After any run that does not complete, `go.sh` repeats the copy-free launch; if that fails, it writes a `stopped:` line and runs nothing more, since later rows would run on a broken device. `summary.md` groups the builds by outcome per row and map kind.

## Running

On a node with one free B300 or H200, naming it in `CUDA_VISIBLE_DEVICES` and the results' directory in `OUT`:

```sh
CUDA_VISIBLE_DEVICES=<GPU> OUT=<new directory> bash go.sh
```

For each ptxas version (`VERSIONS`, default `12.9 13.0 13.1 13.2 13.3 13.4`) and architecture (`ARCHS`, default `sm_100f sm_90a`; the family target `sm_100f` should load on the B300, else set `ARCHS=sm_103a`), it assembles `probe.ptx` with its `.target` line rewritten, in parallel, and dumps the SASS. The CUDA root of version `v` is `$CUDA_ROOT_<v with _ for .>` if set, else `$CUDA_PREFIX<v>`, default `/usr/local/cuda-<v>`; a version without `ptxas` is skipped. The harness and compute-sanitizer come from `CUDA_HOME` (default the newest root found; `SANITIZER` overrides the tool). A build that does not load on this device (the other machine's architecture) gets one `not run` line. Every row then runs with both map kinds (`MAPS`), plainly and under `compute-sanitizer --tool memcheck` (`MODES`), one process at a time, with a 4-second watchdog plainly and 60 seconds under the sanitizer.

Since a deliberate fault must reach no one else's work, `go.sh` refuses to run without `CUDA_VISIBLE_DEVICES`, while an MPS control daemon runs (found by its command line, `nvidia-cuda-mps-control`), or while `nvidia-smi` lists any compute process on the GPU; it repeats the last two checks before each build's rows and stops there if either fails. It numbers devices in PCI bus order (`CUDA_DEVICE_ORDER=PCI_BUS_ID`, as `nvidia-smi` does), addresses `nvidia-smi` by the GPU's bus ID, and logs that ID beside each build's `device=` line. Everything is written under `OUT`, `TMPDIR` included: a new directory, which `go.sh` creates, refusing one that exists, and resolves to an absolute path, a relative one counting from where `go.sh` is run. Its results go to the hardware record, not to this repository; nothing is downloaded. There are 122 rows at the c7 revision (117 at c6), so 244 row runs per mode and build at c7 with both map kinds; expect a few minutes per build plainly and several times that under the sanitizer; `MODES=plain`, fewer `VERSIONS` or `ONLY` shorten it. `ONLY`, a space-separated list of prefixes, runs only the rows whose names start with one of them; since a question row's fault counts only beside its control and calibration, name whole cases (`ONLY=c4` runs `c4`'s 20 rows, `ONLY=c5` `c5`'s 14, `ONLY=c6` `c6`'s 12, and `ONLY=c7` `c7`'s 5). Faulting rows leave Xid lines in the kernel log (recorded as `xid=`) and should end only their own context, which the repeated copy-free launch checks.

The byte-identical runtime sources are in this branch's c6 filing commit `a3ddaec23` and c7 filing commit `fdad62862`. Use the matching source snapshot to reproduce a run: at the c7 revision, `ONLY=c6` selects the c6 rows but uses the later harness. The c6 run used:

```sh
VERSIONS='12.9 13.3' ARCHS='sm_100f' ONLY=c6 CUDA_VISIBLE_DEVICES=<B300> OUT=<new directory> bash hardware/tests/tmap-bounds/go.sh
```

The c7 run used the same command with `ONLY=c7` at its source snapshot.
