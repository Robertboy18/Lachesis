# T1571 (B300) — the paired `tcgen05.mma.cta_group::2.kind::f8f6f4` with E4M3 operands places D as T1544's `kind::f16` does and computes MMA-Sim's `t_fdpa` bit for bit, equal to the one-CTA MMA in every cell

**Question.** PTX says a `.cta_group::2` MMA uses both CTAs of a pair (S:41074–41084) and draws the data path layouts only as figures (Data Path Layout Organization, S:42832–43047); it gives neither the arithmetic nor, for `kind::f8f6f4`, a measured cell map. The model reads E4M3 arithmetic from one-CTA records only (T324 and T091 in [numerics-mma](../../index/numerics-mma.md): MMA-Sim's `t_fdpa`, a 25-bit window) and the paired placement from `kind::f16` ([T1544](../../b300-2026-10-17/T1544/README.md)). Four production CUTLASS FP8 GEMMs issue the paired form: `sgl-fp8-scaled-mm-m256plus.ptx:1891–1924` and `vllm-cutlass-scaled-mm-fp8-m256plus.ptx:1623–1722` (idesc `0x10200010`, M 256 N 128), `sgl-fp8-scaled-mm-m64-256.ptx:1717–1816` (`0x08200010`, M 128 N 128, CUTLASS's 2SM "2×2" atom) and `vllm-cutlass-scaled-mm-fp8-m16.ptx:1988–2087` (`0x08080010`, M 128 N 32).

**Result.** Every mode passed under both ptxas (`VERDICT … PASS`, twelve per build). Placement is T1544's: for M 256, CTA `c` lane `L` column `d + n` holds `D[128c + L][n]`; for M 128 (N 128 and N 32), CTA `c` lane `m + 64h` column `d + n` holds `D[64c + m][n + h·N/2]`. Each CTA's D rows take their A rows only from that CTA's shared memory, and its columns take B half from each CTA's (the test's split supply: CTA `c` holds B columns `[c·N/2, c·N/2 + N/2)`).

| mode | labelled cells matched (no junk, unwritten, extra, missing or duplicated) | each CTA's A labels from its own half | B labels from each half |
| --- | --- | --- | --- |
| `place-m256` (rank 0 issues, D at column 0) | 32,768 of 32,768 | 16,384 | 8,192 |
| `place-m256-odd` (rank 1 issues, D at column 128) | 32,768 of 32,768 | 16,384 | 8,192 |
| `place-m128` | 16,384 of 16,384 | 8,192 | 4,096 |
| `place-m128n32` | 4,096 of 4,096 | 2,048 | 1,024 |

Arithmetic (64 trials of eight kinds per mode; the `total:` lines): the hardware equalled the MMA-Sim port in every cell (`hw vs MMA-Sim port 0 (signed-zero only 0)`), the paired equalled the one-CTA hardware (`paired vs one-CTA hw 0`), and no write left the predicted cells; each alternative failed:

| mode | cells | 24-bit window | 26-bit window | exact sum RZ | port with C though input D is disabled |
| --- | --- | --- | --- | --- | --- |
| `rand-m256` | 2,097,152 | 510,301 | 413,566 | 1,056,240 | |
| `rand-m256-odd` | 2,097,152 | 510,301 | 413,566 | 1,056,240 | |
| `rand-m256-noacc` | 2,097,152 | 440,502 | 352,990 | 657,023 | 954,571 |
| `rand-m128` | 1,048,576 | 255,361 | 207,036 | 528,289 | |
| `rand-m128-noacc` | 1,048,576 | 220,489 | 176,429 | 328,527 | 477,589 |
| `rand-m128n32` | 262,144 | 63,998 | 51,718 | 132,147 | |
| `rand-m128n32-noacc` | 262,144 | 55,242 | 43,983 | 81,786 | 119,373 |
| `ref-m128` (one CTA alone) | 1,048,576 | 255,361 | 207,036 | 528,289 | |

`rand-m256` and `rand-m256-odd` draw the same operands, so their counts coincide; the odd issuer and D at column 128 changed no cell. The structured kinds separate each alternative deterministically (kind 1 the 24-bit window in all 262,144 cells of `rand-m256`, kind 3 the 26-bit window, kinds 0 and 2 the exact sum).

**Method** ([hardware/tests/mma-f8-pair](../../tests/mma-f8-pair/README.md)). Labelled operands whose exact product `D[i][j] = i + 256·j` names its row and column, decoy bytes `2^-9` wherever the reading under test supplies nothing, then random E4M3 trials against a literal port of MMA-Sim's `fdpa.py` and the one-CTA MMA on the same inputs.

**Controls.** In every mode, the one-CTA labelled reference placed every cell (the precondition), and both calibrations fired: LBO and SBO swapped placed no cell, one-CTA and paired (`match 0`; e.g. 32,768 mismatches with 512 and 4,096 junk cells in `place-m256`). Each alternative reading missed: the other M's map (4,096 of 32,768 matched for M 256; 4,096 of 16,384 and 1,024 of 4,096 for M 128), B whole in each CTA (half matched, half duplicated) and, for M 128, A whole in each CTA. The `-noacc` modes' "port with C" alternative fired, so the disabled input D is honoured. Placement and arithmetic are values, not orders: no row is compiler-ordered.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). Under both ptxas the paired probe has exactly one `UTCQMMA.2CTA gdesc, gdesc, tmem, tmem, idesc, UP0` and one `UTCBAR.2CTA.MULTICAST`, the one-CTA probe one `UTCQMMA` and one `UTCBAR` (`sass_check=PASS … other forms 0`).

**Run.** 2026-12-16 23:46–23:47 EST, our B300 node (B300 SXM6 AC, cc 10.3; the pair on SMs 142 and 143), through the agent board as backfill on one GPU; ptxas 13.3.73 and 12.9.86 (`sm_103a`, `nvcc -O3`). Outputs: [outputs/summary.txt](outputs/summary.txt) (both builds' verdicts) and the 13.3.73 build's per-mode files in [outputs/](outputs/); the 12.9.86 build's per-mode files differ from them only in the runtime line (`runtime 12090` for `13030`) and are hashed in [sha256.txt](sha256.txt) with the binaries and full SASS, kept on the node.

**Caveats.** One machine; one CTA pair placement (SMs 142 and 143) per launch. K-major, unswizzled shared layouts only (the production kernels use 128-byte-swizzled descriptors; T1544 found `kind::f16` placement unchanged by swizzle); one MMA per launch (accumulation through a preloaded C, no K chains); an all-zero disable mask; E4M3 only (no E5M2, fp6, fp4); no NaN or infinite operands.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends [T1544](../../b300-2026-10-17/T1544/README.md) (paired `kind::f16` placement) and T324 (one-CTA E4M3 arithmetic) to the paired `kind::f8f6f4` MMA.
