# T1570 (B300) — block-scaled `tcgen05.mma` (`kind::mxf8f6f4`, `kind::mxf4nvf4.block16`) reads its scales where CUTLASS lays them out, each CTA of a pair from its own Tensor Memory, and computes MMA-Sim's functions bit for bit; a UE4M3 scale's top bit is ignored

**Question.** PTX draws the scales' Tensor Memory layout only as figures (S:43195–43671: scale A S:43409–43536, Figures 237, 241; scale B S:43537–43671, Figures 257, 261) and gives `[scale-A-tmem]`, `[scale-B-tmem]` as base addresses (S:44194–44202): not which lane, column and byte each row of A and column of B reads, how a pair splits them, or the arithmetic. A UE4M3 scale's top bit is "padded with zero" (S:3496–3500), so a set one is unspecified. DeepGEMM's FP8 GEMM issues `tcgen05.mma.cta_group::2.kind::mxf8f6f4.block_scale` (`deepgemm-fp8-gemm-1d1d.ptx:796–1226`, sixteen MMAs) after placing its scales with `tcgen05.cp.cta_group::2.32x128b.warpx4` (`:756`, `:765`); FlashInfer's NVFP4 GEMM issues `tcgen05.mma.cta_group::2.kind::mxf4nvf4.block_scale.block16.collector::a::discard` (`fi-mm-fp4-cutedsl.ptx:700–739`) after twelve such copies (`:595–684`). `.collector::a::discard` is PTX's default (S:44262).

**Result.** Placement (both ptxas, every configuration `MATCH`, `disagree=0 predicted_but_inert=0 odd=0`): row `r` of a CTA's A takes its scale from that CTA's lane `r`, column `sfa + r/32`, byte `SFA_ID` (scale_vec::1X) or `q` for K block `q` (4X); column `j` of B takes its scale from lane `32p + j mod 32`, column `sfb + j/32`, byte `SFB_ID` or `q`, read by sub-partition `p` for its own 32 rows; in a pair each CTA reads both from its own Tensor Memory. Every other byte of the region is inert.

| configuration | shape, scales | predicted bytes = agree | inert |
| --- | --- | --- | --- |
| `f8-1cta`, `-id12`, `-id30`, `-swap` | M 128 N 128; SF IDs (0,0), (1,2), (3,0), (2,1) | 640 | 15,744 |
| `f8-pair` (DeepGEMM: idesc `0x10a00000`, SFA 256, SFB 260) | M 256 N 128 | 1,280 | 31,488 |
| `f4-1cta`, `-plain` (no collector qualifier), `-swap` | M 128 N 256 | 4,608 | 11,776 |
| `f4-pair` (FlashInfer: idesc `0x10400480`, `.collector::a::discard`) | M 256 N 256 | 9,216 | 23,552 |

Arithmetic (`ARITH_TOTAL`, identical under both ptxas): MMA-Sim's `st_fdpa` (F 25, e_zero −133) and `gst_fdpa` (G 16, F 35, e_zero −139), rounding toward zero into f32, matched every cell, `mm_sim=0`, `nan=0`, `sentinel=0`; every alternative failed somewhere:

| configuration | cells | F24 | F26 | two-stage | exact |
| --- | --- | --- | --- | --- | --- |
| `f8-1cta` | 294,912 | 69,991 | 42,499 | 32,902 | 78,856 |
| `f8-1cta-id12` | 147,456 | 35,114 | 21,108 | 16,483 | 39,197 |
| `f8-1cta-id30` | 147,456 | 34,690 | 20,937 | 16,845 | 38,657 |
| `f8-1cta-swap` | 147,456 | 35,145 | 21,381 | 16,513 | 39,130 |
| `f8-pair` | 589,824 | 139,545 | 84,444 | 65,485 | 156,873 |

| configuration | cells | F34 | F36 | G8 | zero-sum e_zero | per-product F25 | exact | signed scale |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `f4-1cta` | 589,824 | 1,830 | 1,828 | 1,001 | 397 | 96,067 | 20,260 | 61,419 |
| `f4-1cta-plain` | 589,824 | 1,895 | 1,831 | 995 | 596 | 98,557 | 20,279 | 61,452 |
| `f4-1cta-swap` | 589,824 | 1,873 | 1,839 | 1,022 | 439 | 95,440 | 20,138 | 61,335 |
| `f4-pair` | 1,179,648 | 3,737 | 3,733 | 2,050 | 993 | 192,061 | 40,658 | 122,902 |

In the `scale-msb` campaign (trials 8 and 17, top bits set) MMA-Sim reading the low seven bits matched every cell, while the signed reading failed in 30,743 and 30,676 of 32,768 cells (`f4-1cta`; 61,393 and 61,509 of 65,536 in `f4-pair`), its only failures: the top bit is ignored, not a sign. The copy route matched every cell (`CP_ROUTE_TOTAL … nan=0 mm_sim=0`: 131,072 for `f8-pair`, 262,144 for `f4-pair`), and each half of the paired D equalled the one-CTA MMA (`PAIR_VS_1CTA_TOTAL cfg=f8-pair cells=589824 differ=0`, `cfg=f4-pair cells=1179648 differ=0`). Every verdict: `VERDICT arith … PASS`.

**Method** ([hardware/tests/mma-blockscale](../../tests/mma-blockscale/README.md), `predicted()` in its `test.cu`). A one-hot sweep doubles each byte of the scale region (columns 256–287, every lane, byte and CTA) alone, with operands chosen so D names the changed scale; then random campaigns against MMA-Sim's ports and the alternatives.

**Controls.** `PREDICTOR_SELFCHECK OK` and each sweep's baseline (`off_expected=0`) passed first; the sweep fires positively on 640 to 9,216 bytes per configuration, and moved with the SF IDs and columns in `-id12`, `-id30` and `-swap`. Every alternative failed somewhere, so the comparison distinguishes them. The copy route first poisons the region to `0xFF` (a NaN scale), so `nan=0` shows the MMA read only copied bytes. Placement and arithmetic are values, not orders: no row is compiler-ordered.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). `mxf8f6f4.block_scale` lowers to `UTCQMMA` (`UTCQMMA.2CTA` paired), `mxf4nvf4.block_scale.block16` to `UTCOMMA.BLOCK16` (`.2CTA`), each taking the two shared-memory descriptors and Tensor Memory operands for D and the scales (`gdesc[UR8], gdesc[UR10], tmem[UR20], tmem[UR4], idesc[UR5], tmem[UR16], UP0`), the same with or without `.collector::a::discard`; each `tcgen05.cp.32x128b.warpx4` is one `UTCCP.T.S(.2CTA).4x32dp128bit`; the paired commit is `UTCBAR.2CTA.MULTICAST`. Both ptxas emit the same instruction kinds and counts (registers and addresses aside).

**Run.** 2026-12-16 23:47–23:49 EST, our B300 node (B300 SXM6 AC, cc 10.3), through the agent board as backfill on one GPU; ptxas 13.3.73 and 12.9.86 (`sm_103a`). Outputs: [summary](outputs/summary.txt), [out-13.3.txt](outputs/out-13.3.txt) and [out-12.9.txt](outputs/out-12.9.txt) (equal but for sweep times); `raw_map.txt` (2.5 MB, identical across builds), binaries and full SASS kept on the node, hashed in [sha256.txt](sha256.txt). Two earlier runs (23:30–23:34), before the `scale-msb` campaign and signed-scale alternative were added, gave the same placement and 0 MMA-Sim mismatches (`out.txt` hashed under `earlier/`).

**Caveats.** One machine; the shapes above, one MMA's K (32 or 64); E4M3 with UE8M0 and E2M1 with UE4M3 only (no E5M2, fp6, `scale_vec::2X`, mxf4nvf4 `block32` or UE8M0, K 96 layouts); scales at columns 256–287 only; NaN operands and scales not run. Each scale byte was perturbed alone.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends [T1544](../../b300-2026-10-17/T1544/README.md) (paired placement) and T324 ([numerics-mma](../../index/numerics-mma.md)) to block-scaled MMAs.
