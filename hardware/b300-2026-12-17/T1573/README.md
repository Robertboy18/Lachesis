# T1573 (B300) — the paired disable-output-lane mask names the pair's lanes leader first whichever CTA issues: from rank 1 too, bit `b` disables rank `b / 128`'s lane `b mod 128`, for M 256 and M 128, under ptxas 13.3.73 and 12.9.86

**Question.** For `.cta_group::2` the `{disable-output-lane}` operand is eight 32-bit words, each bit a Tensor Memory lane, the least significant bit of the first word lane 0 (S:43949, S:44170–44189). [T1547](../../b300-2026-12-11/T1547/README.md) showed, with rank 0 issuing, that bits 0–127 are rank 0's lanes and bits 128–255 rank 1's. Either CTA of the pair may issue (Table 55, S:40960–40995: "Issue from a single thread from the CTA-Pair"), and PTX's "lane 0 of the Tensor Memory" does not say whose: when the odd CTA issues, do bits 0–127 still name rank 0's lanes, or the issuer's? The four production CUTLASS FP8 GEMMs pass the eight-word mask to their paired MMAs (e.g. `vllm-cutlass-scaled-mm-fp8-m256plus.ptx:1623`, `{%r916, …, %r916}`; the others at the lines [T1571](../T1571/README.md) gives).

**Result.** The mask's map does not depend on the issuer. With rank 1 issuing, every bit `b` < 256 disabled exactly one lane, rank `b / 128`'s lane `b mod 128` (`disabled=1 written=255 (timeouts 0)`), and the no-bit control disabled none (`disabled=0 written=256`):

- **Full sweep**, rank 1 issuing, ptxas 13.3.73: all 256 bits and the control, for M 256 and M 128 (`full_m256_i1.out` and `full_m128_i1.out`, byte-identical; [outputs/full_m256_i1.out](outputs/full_m256_i1.out)). Checked line by line: 256 of 256 bits name rank `b / 128` lane `b mod 128` with one lane disabled and 255 written.
- **Representative sweep** (T1547's 21 bits, word boundaries and both ends, and the control), both issuers × M 256 and M 128 × ptxas 13.3.73 and 12.9.86: all eight outputs are byte-identical ([outputs/dmask_m256_i1.out](outputs/dmask_m256_i1.out)), and equal T1547's `dmask-run.txt` but for its last line's spelling (`exit=0` there, `exit 0` here).

| bit | → (rank, lane), either issuer | disabled lanes | lanes written (of 256) |
| --- | --- | --- | --- |
| 0 … 127 | rank 0, lane `b` | 1 | 255 |
| 128 … 255 | rank 1, lane `b − 128` | 1 | 255 |
| none (control) | none | 0 | 256 |

So PTX's "lane 0 of the Tensor Memory" is the even CTA's (rank 0's) lane 0 whichever CTA issues: a model places mask bit `128·c + L` at CTA `c` lane `L` with no reference to the issuer.

**Method** ([hardware/tests/cta2-dmask](../../tests/cta2-dmask/README.md), built with `-DISSUER=1`, and `-DMDIM=128u` for M 128). T1547's probe: one SS `kind::f16` paired MMA (idesc `0x10200010`, or `0x08200010` for M 128), D preset to `0xDEADBEEF`, `enable-input-d` false, one mask bit per launch; a lane all-sentinel across D's 128 columns is disabled. Only the issuing rank changes: each CTA still writes its own operand halves, presets and reads its own lanes.

**Controls.** In every sweep the no-bit control wrote all 256 lanes, so the odd issuer's MMA writes every lane of both CTAs and an all-sentinel lane can only be the mask's; each set bit left exactly 255 lanes written. No launch timed out (`timeouts 0` on every line). The rank 0 issuer builds, run beside them, reproduce T1547. The mask is an operand, not an order: no row is compiler-ordered.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). An `ISSUER=1` build differs from the `ISSUER=0` build of the same M and ptxas only in the issuer guard (`LOP3.LUT P0, RZ, R12, R3, RZ, 0xfc, !PT` becomes `ISETP.NE.U32.AND P0, PT, R12, 0x1, PT` and `ISETP.NE.U32.OR P0, PT, R3, RZ, P0` under 13.3.73; the same under 12.9.86 with `ISETP.NE`), addresses, branch targets and end padding. The MMA is `UTCHMMA.2CTA … idesc[UR25], UR8, !UPT` (UR23 under 12.9.86), the mask in UR8…UR15 from `R2UR.BROADCAST`, committed by `UTCBAR.2CTA.MULTICAST`. The `ISSUER=0` dumps under 13.3.73 are byte-identical to T1547's `dmask.sass` and `dmask128.sass` (same sha256).

**Run.** 2026-12-16, our B300 node (B300 SXM6 AC, cc 10.3), through the agent board as backfill on one GPU: the representative sweeps at 23:34 EST (ptxas 13.3.73 and 12.9.86), the full sweeps at 23:39 (M 256) and 23:45 (M 128), ptxas 13.3.73. Binaries and full SASS kept on the node; every output, dump and binary is hashed in [sha256.txt](sha256.txt).

**Caveats.** One machine. The full 256-bit sweep ran for the odd issuer under ptxas 13.3.73 only; 12.9.86 and the even issuer ran the 21 representative bits (T1547's full map for the even issuer was also representative). One bit at a time, so simultaneous bits are inferred to act independently; only `kind::f16` SS with N 128 (the FP8 GEMMs' `kind::f8f6f4` and the Tensor Memory A route not run with a mask, though the mask names lanes, S:44170–44176).

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends [T1547](../../b300-2026-12-11/T1547/README.md) (the mask's map with rank 0 issuing) to the odd issuer.
