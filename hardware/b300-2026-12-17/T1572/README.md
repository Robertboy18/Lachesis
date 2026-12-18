# T1572 (B300) — `tcgen05.cp.32x128b.warpx4` copies source row `r` (16 bytes at `S + 16r`) into lanes `r`, `32 + r`, `64 + r` and `96 + r` at columns `col … col + 3`; with `.cta_group::2` each CTA of the pair copies from its own shared memory into its own Tensor Memory, whichever CTA issues

**Question.** DeepGEMM (`deepgemm-fp8-gemm-1d1d.ptx:756`, `:765`, columns 256 and 260, issued by rank 0) and FlashInfer (`fi-mm-fp4-cutedsl.ptx:595–684`, columns base + 464 … 508) place their block-scale factors with `tcgen05.cp.cta_group::2.32x128b.warpx4` ([T1570](../T1570/README.md) shows where the MMA then reads them). PTX says only that with `.cta_group::2` both CTAs copy "from their shared memory to Tensor Memory" (S:42264–42266), that `.32x128b` requires `.warpx4` (S:42281), and that `.warpx4` multicasts "into all 4 warps" (S:42291–42292); which lanes and columns of which CTA receive each source word, and from which CTA's shared memory, it leaves to the reader. The reading under test places rows by the no-swizzle K-major canonical layout (S:39614–39620; descriptor S:39875–39968).

**Result.** All six modes passed under both ptxas (`words differing from the reading: 0 of 131072`, `VERDICT … PASS`). The map, the same for every mode (`cta 0 lanes 32- 63: cols 260-263 <- r0 S+0+16*(lane-32)` and its siblings):

- CTA `c`'s lane `32w + r` (`w` = 0 … 3, `r` = 0 … 31) holds at column `col + j` the 32-bit word CTA `c` had at shared offset `S + 16r + 4j` (`j` = 0 … 3): each warp quarter receives the same 32 rows, the 32 rows being 512 contiguous bytes (SBO 128).
- `.cta_group::2`: both CTAs receive the copy, each from its **own** shared memory at the same offset, whether rank 0 or rank 1 issues (`g2-*-r0` and `g2-*-r1` differ only in their mode and verdict lines); each CTA has 512 labelled words and 65,024 sentinels.
- `.cta_group::1`: only the issuer's Tensor Memory is written (`cta 1 words: 0 labelled, 0 other, 65536 SENT`).
- DeepGEMM's descriptor (LBO 0, SBO 128, `0x00004008000032a0`) and FlashInfer's (LBO 16, `0x00004008000130c0`) give the same map: one 16-byte column per row, so LBO does not enter.

| mode | `.cta_group`, issuer | descriptor, column | CTA 0 labelled / sentinel | CTA 1 labelled / sentinel |
| --- | --- | --- | --- | --- |
| `g2-dg-r0`, `g2-dg-r1` | ::2, rank 0 / rank 1 | DeepGEMM, 260 | 512 / 65,024 | 512 / 65,024 |
| `g2-fi-r0`, `g2-fi-r1` | ::2, rank 0 / rank 1 | FlashInfer, 464 | 512 / 65,024 | 512 / 65,024 |
| `g1-dg` | ::1, rank 0 | DeepGEMM, 260 | 512 / 65,024 | 0 / 65,536 |
| `g1-fi` | ::1, rank 0 | FlashInfer, 464 | 512 / 65,024 | 0 / 65,536 |

No word anywhere was "other" (neither a label nor the sentinel), so no column outside `col … col + 3` changed.

**Method** ([hardware/tests/cp-warpx4](../../tests/cp-warpx4/README.md)). Every 32-bit word of each CTA's dynamic shared memory holds its own label (`rank << 20 | offset`); Tensor Memory is preset to `0xDEADBEEF` in all 512 columns; one copy at lane 0 with the kernel's own descriptor constant; every word of both CTAs is read back and mapped to its source.

**Controls.** In every mode both ranks reported `wait timeouts 0, labels moved 0, done 1` (every source word still held its label after the copy) and a Tensor Memory base of lane 0 column 0. The sentinel preset makes every unwritten word visible (65,024 per receiving CTA); in the `::1` modes rank 1's all-sentinel Tensor Memory is the negative control. The label carries the source rank, so a copy from the peer's shared memory would have shown `r1` in CTA 0 or `r0` in CTA 1; none did. Placement is decided by the copy itself, not by an order ptxas could set: no row is compiler-ordered.

**First run.** The first run (23:34, outputs hashed under `first-run/`, summary [outputs/first-run-summary.txt](outputs/first-run-summary.txt)) failed every mode on a harness bug: on the B300 `cvta.to.shared` gives rank 1's dynamic shared memory addresses with bit 24 set (`shared labelled 0x1000410-0x1038c10`), aliasing the label's rank field; the labels became offsets from each CTA's dynamic shared base. Its mismatches (`got 0x01132a00, reading 0x00132a00`) were exactly that aliasing.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). Under both ptxas the copy is one `UTCCP.T.S.2CTA.4x32dp128bit tmem[UR], gdesc[UR4]` (`::2`) or `UTCCP.T.S.4x32dp128bit` (`::1`) under an `ELECT`, committed by `UTCBAR.2CTA.MULTICAST [UR], URZ, UR4` or `UTCBAR [UR], URZ` — the instruction [T1570](../T1570/README.md)'s copy route uses.

**Run.** 2026-12-16 23:46 EST, our B300 node (B300 SXM6 AC, cc 10.3), through the agent board as backfill on one GPU; ptxas 13.3.73 and 12.9.86 (`sm_103a`, `nvcc -O3`). Outputs: [outputs/summary.txt](outputs/summary.txt) and the 13.3.73 build's `<mode>.out` in [outputs/](outputs/); the 12.9.86 build's are byte-identical (hashed in [sha256.txt](sha256.txt) with the binaries and the full SASS, which are kept on the node).

**Caveats.** One machine. Only `.32x128b.warpx4`, no-swizzle descriptors with SBO 128, one copy per launch at lane 0 (the kernels issue several back to back, four columns apart), no decompression formats; the other `tcgen05.cp` shapes and multicasts were not run.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · the placement under [T1570](../T1570/README.md)'s copy route.
