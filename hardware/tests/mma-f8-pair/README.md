# mma-f8-pair — paired `tcgen05.mma.cta_group::2.kind::f8f6f4` with E4M3 operands (B300)

The model reads `kind::f8f6f4` E4M3 arithmetic from one-CTA records only (T091, T324: MMA-Sim's `t_fdpa` with a 25-bit window from the terms' raw exponents, truncation of each term, RZ to f32 with subnormals, zero terms at exponent −133, zero results +0). Four production CUTLASS FP8 GEMMs issue it paired, with instruction descriptors `0x10200010` (M 256, N 128), `0x08200010` (M 128, N 128, CUTLASS's 2SM "2×2" atom) and `0x08080010` (M 128, N 32): F32 D, E4M3 A and B, K-major, no negation, an all-zero disable-output-lane mask. No record runs it paired. This test asks, on the B300:

- **(a)** whether the paired arithmetic equals MMA-Sim's function and the one-CTA hardware result on the same inputs, cell by cell, bit for bit;
- **(b)** where D's cells lie in each CTA for M 256 and M 128, and which A rows and B columns each CTA's shared memory supplies. The prediction is T1544's `kind::f16` placement: for M 256, CTA `c` lane `L` column `d+n` holds `D[128c+L][n]`; for M 128, CTA `c` lane `m+64h` column `d+n` holds `D[64c+m][n+h·N/2]` (`m<64`, `h∈{0,1}`, `n<N/2`). The supply reading is T1544's (and T324's `bsplit`): CTA `c` holds A rows `[c·M/2, c·M/2+M/2)` and B columns `[c·N/2, c·N/2+N/2)`, each from its row 0.

## One launch

`probe<G>` (from T324's harness) runs either one two-CTA cluster (`G = 2`, launched with a cluster-dimension attribute; the issuing rank is a parameter) or independent one-CTA blocks (`G = 1`, each issuing its own MMA). Every `tcgen05` instruction in `probe<G>` names `cta_group::G`. Each CTA copies its own 12 KiB shared image, built on the host (A rows at byte 0, B rows at 4096, a guard after them; K-major, no swizzle, 16-byte row granules at `(r/8)·256 + (k/16)·128 + (r%8)·16`, so LBO 128 and SBO 256), and every byte not supplied is a decoy E4M3 `2^-9`. It allocates 256 Tensor Memory columns, fills all of them from a host image (C in the predicted D cells, the sentinel `0xDEADBEEF` elsewhere), and issues one MMA in the production form (`[d], adesc, bdesc, idesc, {0,…}, p`). It then commits (paired: `.multicast::cluster` to both CTAs), waits on its own barrier for at most 100 ms of `%globaltimer`, and reads every lane and column back. The host has a 5-second watchdog per launch. Shared addresses in asm come only from `__cvta_generic_to_shared`.

## Modes (`./test --list`; one per process)

| Mode | Shape, idesc | What varies |
|---|---|---|
| `place-m256` | paired M 256 N 128, `0x10200010` | labelled placement, B split, rank 0 issues, D at column 0 |
| `place-m256-odd` | same | rank 1 issues, D at column 128 |
| `place-m128` | paired M 128 N 128, `0x08200010` | labelled placement of the 2×2 atom |
| `place-m128n32` | paired M 128 N 32, `0x08080010` | labelled placement |
| `rand-m256`, `rand-m256-noacc`, `rand-m256-odd` | M 256 N 128 | random arithmetic; accumulate on, off, and rank 1 issuing with D at column 128 |
| `rand-m128`, `rand-m128-noacc` | M 128 N 128 | random arithmetic, accumulate on and off |
| `rand-m128n32`, `rand-m128n32-noacc` | M 128 N 32 | random arithmetic, accumulate on and off |
| `ref-m128` | one-CTA M 128 N 128, `0x08200010` | the one-CTA reference alone: T324's measurement repeated in this harness |
| `types` | one-CTA M 128 N 128, `0x08200010` with atype and btype set | the element type of A and B: E4M3 (the control), E5M2, E2M3, E3M2, E2M1 |

Every mode starts with the labelled phase. The `rand-` modes then run the random phase on the D map that phase confirmed, and only if it passed. In each random trial, the one-CTA reference (`G = 1`, M 128, the same N; two blocks for an M 256 problem) runs on the same A, B and C.

## Labelled phase (answers (b))

Operands carry labels whose MMA product is exact in E4M3 and f32: A row `i` and B column `j` give `D[i][j] = i + 256·j`. K slots 0–7 hold bit `t` of `i` (A) times `2^t` (B); slots 8–14 hold 256 (A) times bit `t` of `j` times `2^t` (B); the rest are zero. Any product that reads a decoy byte leaves a non-integer ("junk"), and a cell the MMA never writes keeps the sentinel ("unwritten"). Each row prints cells, matches, mismatches, junk, unwritten, extra (non-sentinel cells outside the map), and missing or duplicated products over the whole M×N grid.

- **Question:** the paired MMA on split images. Every cell must match the predicted map, with no junk, unwritten, extra, missing or duplicated cell. The row is followed by counts per CTA of which half the A-row and B-column labels came from. Under split images, a label from half `h` can only have been read from CTA `h`'s shared memory, because the other CTA holds decoys there.
- **Precondition:** the one-CTA reference with the same labels must place every cell (lane `L` column `n` = `D[128b+L][n]`, T324's layout). Otherwise the harness is in doubt.
- **Calibrations (must fire, whatever the paired reading):** the same launches with LBO and SBO swapped (T324's layout 1), one-CTA and paired, must fail to place the labels.
- **Alternative readings (PASS needs each to miss):** the other M's map applied to the question's data; the B columns whole (all N) in each CTA; for M 128, the A rows whole (all 128) in each CTA. If the question fails, any alternative that places every cell is named: that is the reading the hardware follows.

## Random phase (answers (a))

There are 64 trials (capped at 60 s), eight kinds in turn. Kinds 0–3 are structured, so the alternatives fail deterministically. Kind 0 (T324's) is `256·256 − 256·256 + 2^-18` with C 1. Kind 1 adds `2^-9` with C 0. Kind 2 adds 0 with C `2^-149`. Kind 3 adds `2^-9·0.5` with C 0. Kinds 4–6 use random E4M3 codes over the whole range except NaN (1 in 16 a signed zero; subnormals and both signs included), with C, respectively, `(i%7−3)·2^28`; 1/5 zero, 1/4 cancelling (the negated RZ of the exact product sum) and otherwise exponents in [−12, 8] (T091's mix); or a random f32 over every finite exponent, subnormals included. Kind 7 has signed-zero operands with C either a random f32 or a signed zero. In `-noacc` modes, Tensor Memory still holds C, and the prediction uses C = +0.

Per kind and in total, each mode prints cells and its mismatch counts. These are: hardware vs the MMA-Sim port, with the subset where both values are zeros of different sign shown apart; paired vs one-CTA hardware; and one-CTA hardware vs the port. The **alternatives, which must fire**, are a 24-bit window, a 26-bit window and the exact sum rounded once toward zero; `-noacc` modes add the port computed with C (showing that the disable is honoured). Writes outside the map are counted too. The port follows `fdpa.py` literally: `frexp_and_normalize` (E4M3 subnormal exponent −6, f32 −126), product exponent `e_a + e_b`, zero terms at −133, each term truncated at `2^(e_max − 25)`, an exact sum, RZ to f32 with subnormals, `+ 0.0`. The exact-sum alternative uses a TwoSum, so it stays exact across C's whole range.

## Element types (`types`)

After the labelled phase (its one-CTA rows confirm the D map), the predictor's self-check runs on the host: MMA-Sim's `fp4_value_table`, hand values of each type (E2M1 container `0x18` = 4, E3M2 `0x0C` = 1 and `0x1C` = 16, E2M3 `0x08` = 1, E5M2 `0x3C` = 1, infinities and NaNs), MMA-Sim's subnormal exponents, the packed bytes, and one E2M1 cell that separates F 25 from F 26. Then, for each type, A and B both of that type: the idesc's atype (bits 7–9) and btype (bits 10–12) are its code from PTX's Table 51 (S:40094–40122: E4M3 0, E5M2 1, E2M3 3, E3M2 4, E2M1 5). Operands are uniform over the type's finite codes (zeros and subnormals included); C is a random f32 over every finite exponent (trial 0) or T091's mix (trial 1); accumulate on; two trials of 16,384 cells.

The prediction is MMA-Sim's `TCGen05MMA` for `kind::f8f6f4` (`nv_ptx/sim.py:157-177`): `t_fdpa` with F 25, RZ to f32, zero terms at −133, one window over all 32 products (`L_max` 32). Its decoders (`decode_uint8_to_fp6_fp4`, `helper.py:62-70`): sign, exponent and mantissa bits, bias `2^(E−1) − 1`, subnormals at `1 − bias` (E5M2 −14, E3M2 −2, E2M3 and E2M1 0); E5M2's top exponent holds infinities and NaNs (never generated here). E4M3's port is the one above, unchanged.

fp4 and fp6 run in two shared-memory forms, since PTX gives two: **byte**, each element in its own byte (S:34245–34251: E2M1 in bits 5:2, E3M2 and E2M3 in bits 5:0, the rest padding), and **packed**, tcgen05's shared-memory form for `.kind::f8f6f4`'s Dense-K 32 (S:42788–42815, "padding needed after 16 elements"), which is also how MMA-Sim's own harness feeds the B300 (`tcgen05_pack_operand`, `mmasim_kernels/nv_ptx/kernels/tcgen05mma.h:164-203`): each 16 elements' codes contiguous, low bits first (E2M1: element 2i in byte i's low nibble), in the first 8 (fp4) or 12 (fp6) bytes of their 16-byte granule, the rest padding. E4M3 and E5M2 have one form.

Per type and form, one line `TYPES type= code= layout= trials= cells= mm_sim= mm_F24= mm_F26= mm_exact= [mm_container=] outside=`: mismatches against the port and against the alternatives (24- and 26-bit windows; the exact sum rounded once toward zero, summed in 128-bit integers so that E5M2's wide products stay exact; for the byte form, the wrong container, E2M1 read from bits 3:0 and fp6 from bits 7:2), and writes outside the D map. The first 3 mismatching cells per form print as `EDGE` with their C and the A row's and B column's element codes. Then `PADDING type= layout= cells= differing=`: trial 0's operands rerun with random nonzero padding (byte: every container's padding bits; packed: every granule's padding bytes), counting cells that differ from the zero-padding run; data only, no verdict. `VERDICT types type= layout= PASS|FAIL` is PASS iff `mm_sim` is 0. The mode's own `VERDICT types` is PASS iff every type matches the port in some form, INCONCLUSIVE if the self-check fails. (run.sh's summary prints a file's first `VERDICT` line, here E4M3's.)

## Verdict

`VERDICT <mode> PASS` needs three things. First, the labelled question places every cell, the precondition holds, both calibrations fire, and no alternative places every cell. Second, for `rand-` modes, 0 mismatches against the port, 0 between the paired and one-CTA hardware, and 0 writes outside the map. Third, each alternative arithmetic mismatches at least one cell (and, without accumulation, so does the port with C). **FAIL** means a calibrated question row disagrees: the placement misses, or the paired hardware differs from the port or from the one-CTA hardware. **INCONCLUSIVE** means a calibration did not fire, the one-CTA precondition failed, an alternative also fits, a wait timed out, or a CUDA call failed. A signed-zero-only count equal to the port count would mean the hardware keeps the sign that MMA-Sim's `+ 0.0` drops. The one-CTA column shows whether that sign behaviour is also present without pairing.

## SASS and running

`run.sh` builds `test.cu` with each toolchain in `TOOLCHAINS` (default `/usr/local/cuda-13.3 /usr/local/cuda-12.9`; `nvcc -O3 -gencode arch=compute_103a,code=sm_103a`, under `ulimit -v 128 GiB`). It saves `cuobjdump -sass` and an excerpt of the MMA and commit lines. Its audit (`sass_check=`) requires exactly one `UTCQMMA.2CTA` and one `UTCBAR.2CTA.MULTICAST` in `probe<2>`, and exactly one `UTCQMMA` and one `UTCBAR` in `probe<1>`. It then runs every mode under `timeout 180`, one process each. Judge each toolchain's rows by its own SASS and calibrations, and never pool them.

```sh
# the caller holds one GPU through the agent-bus board; run.sh never chooses one
CUDA_VISIBLE_DEVICES=<gpu> hardware/tests/mma-f8-pair/run.sh /abs/new/dir-outside-the-repo
ASSEMBLE_ONLY=1 hardware/tests/mma-f8-pair/run.sh /abs/dir   # builds and audits only
```

Output goes to `<dir>/ptxas-<version>/`: `toolchain.txt`, `build.txt`, `test`, `test.sass`, `sass-excerpt.txt`, and one `<mode>.txt` per mode ending in its `VERDICT` and exit status. Each mode needs at most a few launches per trial and well under a minute, mostly host-side prediction.

## What it leaves out

Swizzled and MN-major shared layouts (T1544 found the `kind::f16` placement unchanged by swizzle; the production kernels' 128-byte-swizzled descriptors are not used here), chains of MMAs over K (accumulation is tested through a preloaded C), nonzero disable masks, E5M2, fp6 and fp4 operands paired or mixed (A and B of different types; `types` is one-CTA, both operands one type), and NaN or infinite operands (D37). The device cannot bound a cluster barrier's wait by time; the host watchdog and `timeout` bound the process instead.
