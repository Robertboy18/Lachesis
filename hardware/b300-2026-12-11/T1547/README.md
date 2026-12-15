# T1547 (B300) — where the paired `tcgen05.mma.cta_group::2` disable-output-lane mask sends each bit: the eight words span the CTA pair contiguously, low half the leader's 128 lanes, high half the follower's

**Question.** The paired MMA takes an optional `{disable-output-lane}` vector (PTX S:43949, S:44170–44189): for `.cta_group::2` it is **eight** 32-bit words, each bit a lane of Tensor Memory, the least significant bit of the first word lane 0, a set bit meaning that lane of D is not updated. For the pair, M = 256 lays D over 256 lanes across the two CTAs ([T1544](../T1544/README.md): CTA `c` lane `L` holds `D[128·c + L]`). Which CTA's lane does each of the 256 mask bits disable? This is the placement T1544 did not cover; the task asks it "one bit at a time, which CTA's lane loses output."

**Result.** Each bit disables exactly one lane, and the 256 bits map **contiguously** across the pair: **bits 0–127 are the leader CTA's (rank 0) lanes 0–127; bits 128–255 are the follower CTA's (rank 1) lanes 0–127**. So word `w` (bits 32w … 32w+31) covers rank `w / 4`'s lanes `32·(w mod 4) … 32·(w mod 4) + 31`; the first four words are the leader's, the last four the follower's. Bit `b` → rank `b / 128`, lane `b mod 128` — the same row index `128·c + L` as T1544's M = 256 D placement. The no-bit control disabled no lane.

One SS M = 256 N = 128 `kind::f16` paired MMA with D preset to the sentinel `0xDEADBEEF`, `enable-input-d` false (`D = A*B = i + 256n`), the eight-word mask with one bit set; a disabled lane keeps the sentinel across all 128 D columns, every other lane holds the MMA result ([hardware/tests/cta2-dmask](../../tests/cta2-dmask/README.md)). Sweep (device B300 SXM6 AC, cc 10.3; ptxas 13.3.73; full log [outputs/dmask-run.txt](outputs/dmask-run.txt)):

| bit | → (rank, lane) | #disabled lanes | #lanes written (of 256) |
| --- | --- | --- | --- |
| 0, 1, 2 | rank 0, lanes 0, 1, 2 | 1 | 255 |
| 31, 32, 33 | rank 0, lanes 31, 32, 33 | 1 | 255 |
| 63, 64, 65 | rank 0, lanes 63, 64, 65 | 1 | 255 |
| 95, 96, 127 | rank 0, lanes 95, 96, 127 | 1 | 255 |
| 128, 129 | **rank 1**, lanes 0, 1 | 1 | 255 |
| 159, 160 | rank 1, lanes 31, 32 | 1 | 255 |
| 191, 192 | rank 1, lanes 63, 64 | 1 | 255 |
| 223, 224, 255 | rank 1, lanes 95, 96, 127 | 1 | 255 |
| ≥ 256 (control) | none | 0 | 256 |

Every selected bit disabled exactly one lane (the other 255 of the 256 pair lanes written); crossing the word-3/word-4 boundary (bit 127 → 128) is exactly where the disabled lane moves from the leader's lane 127 to the follower's lane 0. No launch timed out.

**M-independent (the 2×2 atom too).** The same harness built for **M = 128 N = 128** (`-DMDIM=128u`; idesc `0x08200010`, the CUTLASS 2SM 2×2 atom whose D layout T1544 gives as CTA c lane m+64h col d+n = D[64c+m][n+h·N/2]) produced **byte-identical output** — the same bit → (rank, lane) map, same per-bit single disabled lane, same control. So the mask disables **Tensor Memory lanes**, not logical D rows: the lane map does not move when the D layout changes from M = 256 (one row per lane) to M = 128 (the 2×2 atom). One mask rule covers both M (the M = 128 and M = 256 cubins differ only in the idesc M field, `UMOV UR25, 0x08200010` vs `0x10200010`).

**Reading.** The eight-word mask is the pair's 256-lane D laid out leader-then-follower, bit `128·c + L` ↔ CTA `c` lane `L`, consistent with T1544's M = 256 accumulator placement. PTX's "least significant bit of the first element … lane 0 of the Tensor Memory" (S:44173–44175) is lane 0 of the **leader**; the follower's lanes are the mask's high 128 bits. A model that refuses `.cta_group::2`'s disable mask forbids nothing the kernels need (FA4's paired MMAs pass no `{disable-output-lane}`); a model that admits it must place each bit as this record shows.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). ptxas lowers `{m0 … m7}` to the eight consecutive uniform registers UR8…UR15 (`R2UR.BROADCAST`), and the paired MMA reads them as `UTCHMMA.2CTA … idesc[UR25], UR8, !UPT`; `idesc[UR25]` is `0x10200010` (M = 256 N = 128 `kind::f16`, fed by `UMOV UR25, 0x10200010`). Full dump kept on the node, hashed in [sha256.txt](sha256.txt).

**Run.** 2026-12-11, our B300 node (B300 SXM6 AC), through the agent board as backfill on one GPU, one launch per swept bit under a host time limit. The M = 256 sweep is [outputs/dmask-run.txt](outputs/dmask-run.txt); the M = 128 sweep (`-DMDIM=128u`) produced byte-identical text, so it is not duplicated — its distinct cubin and SASS are kept on the node and hashed in [sha256.txt](sha256.txt) (`dmask128.*`).

**Caveats.** One machine, one ptxas (13.3.73): HW+ on the B300 under that ptxas. One bit at a time only (no multi-bit masks run; the per-bit map composes trivially if bits act independently, which the single-bit sweep does not by itself prove for simultaneous bits). Measured for M = 256 and M = 128 N = 128; other N, the Tensor-Memory-operand (TS) route and f8f6f4/tf32 kinds were not run, but the mask is lane-based (it names Tensor Memory lanes, S:44170–44176), so the bit → (CTA, lane) map is expected to be the same wherever the pair's 256 lanes are used.

Status: HW+ · B only · ptxas 13.3.73 · extends [T1544](../T1544/README.md) (paired MMA accumulator placement) to the disable-output-lane mask.
