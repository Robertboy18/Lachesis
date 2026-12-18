# mma-blockscale: where a block-scaled `tcgen05.mma` reads its scale factors, and what it computes

`test.cu` asks two questions about the block-scaled MMAs the production kernels issue, on the B300 (`sm_103a`):

- `.kind::mxf8f6f4.block_scale` (scale_vec::1X): E4M3 A and B, UE8M0 scales, K = 32. DeepGEMM issues it paired, M 256, N 128 (idesc `0x10A00000`).
- `.kind::mxf4nvf4.block_scale.block16` (scale_vec::4X): E2M1 A and B, UE4M3 scales, K = 64. FlashInfer's NVFP4 GEMM issues it paired, M 256, N 256, spelled with `.collector::a::discard`, which PTX makes the default (S:44262).

**Placement (the sweep).** Every scale byte starts at 1.0 (UE8M0 `0x7F`, UE4M3 `0x38`). Operands are chosen so D shows which scale changed: for mxf8f6f4 every element is 1.0 (D = 32); for mxf4nvf4 the elements of K block q are 0.5, 1, 2, 4 in both A and B (D = 340), so doubling one scale of block q adds 4, 16, 64 or 256 and names q. Then each byte of the scale region (Tensor Memory columns 256–287, all 128 lanes, all four bytes, in every CTA) is set to 2.0 alone, and the D cells that change are recorded (`raw_map.txt`). A byte changing nothing is inert. The record compares every byte with the reading below: the cells it changes must be exactly the predicted ones, and every predicted byte must change them.

The reading (PTX's Figures 237, 241, 257 and 261, as CUTLASS lays scale factors out): row `r` of a CTA's A takes its scale for block `q` from lane `r`, column `sfa + r/32`, byte `q` (at 1X, byte `SFA_ID`); column `j` of B takes its scale from lane `32p + j mod 32`, column `sfb + j/32`, byte `q` (at 1X, `SFB_ID`), read by sub-partition `p` for its own 32 rows, in every CTA that computes column `j`.

**Arithmetic.** Random operands and scales, written to the bytes the sweep found, every other byte of the region random, compared cell by cell with ports of MMA-Sim's block-scaled functions (microsoft/MMA-Sim 44b3ac0, `src/mmasim/mmasim/arithmetic/fdpa.py`: `st_fdpa` for mxf8f6f4 with F 25, e_zero −133; `gst_fdpa` for mxf4nvf4 with G 16, F 35, e_zero −139; both rounding toward zero into f32), and with alternatives that must fail somewhere: for mxf8f6f4 a 24- or 26-bit window, the products' own window scaled and then joined with C, an exact sum; for mxf4nvf4 a 34- or 36-bit window, groups of 8, a zero-sum group taking e_zero, one term per product in a 25-bit window, an exact sum, the UE4M3 byte's top bit (which PTX pads with zero, S:3496–3500) read as a sign. Campaigns (one launch each, every cell of the tile): random, accumulate, wide scales, a large C (the window), cancellation, overflow, underflow, subnormal operands, scales against C (mxf8f6f4); random, accumulate, a large C, zero-sum groups, subnormal scales, spread scales, a dominant C, zero scales, scale bytes with the top bit set (mxf4nvf4).

**Two more checks.** The production route: scales placed by eight `tcgen05.cp.32x128b.warpx4` from a 32-lane table in shared memory (DeepGEMM's descriptor: LBO 0, SBO 128), with the region first poisoned to `0xFF` (a NaN scale in both formats), compared with the same prediction. The pair: each half of the paired MMA's D against the one-CTA MMA on the same rows, bit for bit.

**Edges** (`edges` mode, `edges_of`). Fixed vectors on `f8-1cta` and `f4-1cta`, vector `v` in row `v` of A and column `v` of B, every other element zero and every other scale neutral, read at `D[v][v]`: each puts MMA-Sim's D one cell away from one alternative's (the window one bit narrower or wider, a cancelled group taking e_zero, a signed UE4M3 scale), plus value checks (scales adding, subnormal products lifted by scales), a NaN scale in each format, and `kind::mxf4nvf4` groups of zero products or under a zero scale beside a small C (T1575: anchoring either at its scales' exponent fails). `EDGE` lines print the inputs, D and every candidate; `VERDICT edges cfg=… PASS` means D equalled MMA-Sim's on every non-NaN vector. Lachesis decides the same vectors (`Tests/Numerics.lean`, `t1574` and `anchors`).

**Configurations.** `f8-1cta` (SF IDs 0, 0), `f8-1cta-id12` (1, 2), `f8-1cta-id30` (3, 0), `f8-pair` (DeepGEMM's shape and columns: SFA 256, SFB 260), `f4-1cta`, `f4-1cta-plain` (no collector qualifier), `f4-pair` (FlashInfer's shape), and `f8-1cta-swap`, `f4-1cta-swap` (SFA above SFB at other columns).

**Output.** Per configuration: `PLACEMENT … MATCH|DIFFER`, `ARITH` per campaign with mismatch counts for each candidate and how many cells each alternative separates from MMA-Sim's, `CP_ROUTE_TOTAL`, `PAIR_VS_1CTA_TOTAL`, and `VERDICT arith cfg=… PASS|FAIL`: PASS means MMA-Sim's function matched every cell, every alternative failed somewhere, the copy route matched, and (paired) each half equalled the one-CTA result.

```sh
CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <output directory on scratch> all|edges [cfg ...]
```

`run.sh` builds with ptxas 13.3 and 12.9, keeps each build's SASS and a `UTC…` excerpt, and runs each build.
