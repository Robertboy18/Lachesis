# cta2-dmask: where the paired MMA's disable-output-lane mask sends each bit

`dmask.cu` asks, for the paired `tcgen05.mma.cta_group::2.kind::f16` MMA, which Tensor-Memory lane of which CTA each bit of the **disable-output-lane** mask disables. For `.cta_group::2` the mask is a vector of **eight** 32-bit words (PTX S:44170–44189, Table at S:44181); each bit is a lane, the least significant bit of the first word is lane 0, and a set bit means "that lane of D is not updated."

**The probe.** One SS M = 256 N = 128 `kind::f16` paired MMA (mode 0 of [cta2-mma/pair_mma_layout.cu](../cta2-mma/pair_mma_layout.cu): A `A[r][0]=i, A[r][1]=1`, B `B[n][0]=1, B[n][1]=256n`, so `D[r][n] = i + 256n`, a well-formed M = 256 N = 128 descriptor `0x10200010`), in a two-CTA cluster, the issuer rank `ISSUER` (default 0). Every D cell is preset to the sentinel `0xDEADBEEF` with `tcgen05.st` before the MMA; `enable-input-d` is false (`D = A*B`). A lane the mask disables keeps the sentinel across all 128 D columns; every other lane holds the MMA result. The host sets **one bit at a time** (bit index `b`, word `b/32`, position `b%32`) and reports which `(rank, lane)` is all-sentinel, with a control `b ≥ 256` (no bit set). `argv[1]`, if given, runs a single bit.

The MMA, its mask operand and the alloc/commit/dealloc are the paired lowering `cta2-mma` and `cta2-pair` use; this file adds only the mask and the per-lane sentinel check.

**Build and run** (one free B300):

```sh
nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -lcuda dmask.cu -o dmask
CUDA_VISIBLE_DEVICES=<one free B300> ./dmask        # sweeps representative bits (M = 256)
nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -lcuda -DMDIM=128u dmask.cu -o dmask128
CUDA_VISIBLE_DEVICES=<one free B300> ./dmask128     # M = 128 (the 2x2 atom); same lane map
nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -lcuda -DISSUER=1 dmask.cu -o dmask_i1
CUDA_VISIBLE_DEVICES=<one free B300> ./dmask_i1     # rank 1 issues (M = 256)
nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -lcuda -DMDIM=128u -DISSUER=1 dmask.cu -o dmask128_i1
CUDA_VISIBLE_DEVICES=<one free B300> ./dmask128_i1  # rank 1 issues (M = 128)
```

`MDIM` (default 256) sets M; M = 128 is the CUTLASS 2SM 2×2 atom whose D layout differs, and the mask map is the same (the mask names Tensor Memory lanes, not D rows).

**The odd issuer.** `ISSUER` (default 0) is the rank whose thread 0 issues the MMA and its multicast commit; PTX lets either CTA of the pair issue (Table 55, S:40960–40995: "Issue from a single thread from the CTA-Pair"). With `-DISSUER=1` everything else is as before: each CTA writes its own A and B halves, presets the sentinel and reads its own lanes, and the per-bit sweep and control are the same. The question is whether bit `b` still disables rank `b / 128`'s lane `b mod 128` (the mask names ranks, leader first, whoever issues) or the issuer's lanes come first (bits 0–127 now rank 1's). The sentinel check reads only which lanes keep the sentinel, so it does not depend on where the odd issuer's D lands, provided the no-bit control leaves no lane all-sentinel. The default build is unchanged: its cubin and host code are identical to those before `ISSUER` was added, under ptxas 13.3.73 and 12.9.86; an `ISSUER=1` build differs only in the issuer guard ([sass-excerpts.txt](sass-excerpts.txt)). The output does not name the issuer: keep each binary's output apart by its name.

Record: [T1547](../../b300-2026-12-11/T1547/README.md).
