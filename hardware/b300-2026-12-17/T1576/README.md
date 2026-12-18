# T1576 (B300) — one-CTA `tcgen05.mma.kind::f8f6f4` with E5M2, E2M3, E3M2 or E2M1 operands computes MMA-Sim's `t_fdpa` bit for bit, as E4M3 does; the 6- and 4-bit operands are read from tcgen05's packed shared-memory form, not one element per byte, and its padding bytes are ignored; ptxas 13.3.73 and 12.9.86

**Question.** The model reads `kind::f8f6f4` arithmetic only for E4M3 (T324, T1571). PTX gives the element types' instruction-descriptor codes (Table 51, S:40017; atype S:40106–40110, btype S:40118–40122: E4M3 0, E5M2 1, E2M3 3, E3M2 4, E2M1 5) but not the arithmetic (S:43942–44200). For the 6- and 4-bit types PTX gives two layouts:
- `mma`'s 8-bit container: E2M1 in bits 5:2, E3M2 and E2M3 in bits 5:0, the rest padding (S:34245–34251);
- tcgen05's shared-memory packing: at a Dense-K of 32, "padding needed after 16 elements" (S:42788–42815, Figures 207–209). This section is titled for `.kind::mxf8f6f4`.

**Result.** Each type, in the layout the hardware reads, matched MMA-Sim in every cell under both ptxas, and every alternative failed. The two outputs differ only in their runtime-version line ([outputs/types-13.3.txt](outputs/types-13.3.txt), [outputs/types-12.9.txt](outputs/types-12.9.txt)).

| type (code) | layout | cells off MMA-Sim | 24-bit window | 26-bit window | exact sum | container misread | padding set: cells differing |
| --- | --- | --- | --- | --- | --- | --- | --- |
| E4M3 (0), control | byte | 0 of 32,768 | 9,139 | 5,754 | 11,061 | — | — |
| E5M2 (1) | byte | 0 of 32,768 | 9,116 | 6,230 | 11,529 | — | — |
| E2M3 (3) | packed | 0 of 32,768 | 1,430 | 783 | 7,620 | — | 0 of 16,384 |
| E3M2 (4) | packed | 0 of 32,768 | 1,854 | 1,069 | 8,191 | — | 0 of 16,384 |
| E2M1 (5) | packed | 0 of 32,768 | 1,465 | 855 | 7,859 | — | 0 of 16,384 |
| E2M3 (3) | byte | 26,513 of 32,768 | 26,511 | 26,545 | 29,551 | 26,488 | 10,131 of 16,384 |
| E3M2 (4) | byte | 26,508 of 32,768 | 26,492 | 26,538 | 29,571 | 26,486 | 10,139 of 16,384 |
| E2M1 (5) | byte | 26,269 of 32,768 | 26,232 | 26,305 | 29,448 | 25,991 | 9,919 of 16,384 |

Each type's subnormal exponent, on one fixed vector: A[0][0] = B[0][0] = code 1 (the smallest subnormal), every other element zero, and C[0][0] between the window's bottom under the product's raw exponent and under its value's leading bit. The hardware gave MMA-Sim's D (the product alone, C truncated) every time, and the normalized reading's (the product plus C) never.

| type, layout | C | D (hardware = MMA-Sim) | normalized |
| --- | --- | --- | --- |
| E4M3, byte | 2^−40 | `36800000` (2^−18) | `36800002` |
| E5M2, byte | 2^−55 | `2f800000` (2^−32) | `2f800001` |
| E2M3, packed | 2^−28 | `3c800000` (2^−6) | `3c800002` |
| E3M2, packed | 2^−31 | `3b800000` (2^−8) | `3b800001` |
| E2M1, packed | −2^−27 | `3e800000` (2^−2) | `3e7fffff` |

So:
- E5M2 and the 6- and 4-bit types take E4M3's arithmetic: MMA-Sim's `t_fdpa`, a 25-bit window from the raw exponents, each term truncated, then RZ into f32 with subnormals. The window is neither 24 nor 26 bits, and the sum is not exact. A subnormal product's exponent is the sum of its operands' subnormal exponents (E5M2 −14, E3M2 −2, E2M3 and E2M1 0), not that of its leading bit.
- The 6- and 4-bit operands are read packed: 16 elements' codes back to back, low bits first, in the first 8 (E2M1) or 12 (E2M3, E3M2) bytes of each 16-byte granule. The rest of the granule is padding, and what it holds changes no cell.
- The byte layout of `mma`'s container fails in about four cells of five; setting its padding bits changes D, because the hardware reads them as packed data.

**Method** ([hardware/tests/mma-f8-pair](../../tests/mma-f8-pair/README.md), mode `types`, added here; `ASSEMBLE_ONLY=1 run.sh <dir>` built both toolchains, then `test types` ran in each).
- One CTA, M 128, N 128, idesc `0x08200010` with atype and btype set to the type's code, accumulating onto a random finite f32 C.
- The labelled phase first confirms T324's D map; for each type it is followed by two random trials of 16,384 cells.
- A and B are uniform over each type's codes, zeros and subnormals included. E5M2 uses finite codes only.
- Prediction: a host port of MMA-Sim 44b3ac0, `t_fdpa` (`arithmetic/fdpa.py:27–44`, `:85–102`) with `nv_ptx/sim.py:157–166`'s parameters (F 25, RZ-FP32, zero exponent −133). The 6- and 4-bit decoders are `helper.py:9–15` and `:62–70`.
- The packed form is MMA-Sim's harness layout (`tcgen05_pack_operand`, `mmasim_kernels/nv_ptx/kernels/tcgen05mma.h:164–203`).
- The padding campaign repeats one trial with random bits in every padding position: the unused bits of each byte container, or the unused bytes of each packed granule. It counts the cells that differ from the zero-padding run.
- Random codes almost never put a subnormal product at the window's top, so a fixed vector per type (`SUBNORMAL` lines) tests the subnormal exponent, as T1574's edge vectors did for the block-scaled kinds.

**Controls.**
- The labelled one-CTA reference matched 16,384 of 16,384 cells, and the swapped-LBO/SBO calibration fired (16,384 mismatches).
- `SELFCHECK predictor: 47 of 47 checks pass`: MMA-Sim's fp4 value table, hand values of each type, the subnormal exponents, infinities and NaNs.
- E4M3 is the control, and it gives T324's verdict again.
- Each alternative is separated: the windows and the exact sum by 783 to 11,529 cells, the container misread by about 26,000, and the normalized exponent on its vector.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). Only host code changed. Each build's full `test.sass` is byte-identical to T1571's under the same ptxas, and run.sh's audit passes (`probe<1>: UTCQMMA 1, UTCBAR 1`). The element types travel in the instruction descriptor, a runtime operand.

**Run.** 2026-12-17, 03:06:58–03:08:12 EST and again, with the subnormal vectors added, 03:30:59–03:31:43 EST, our B300 node (B300 SXM6 AC, cc 10.3). The second run's random lines equal the first's, as the seed is fixed; the outputs here are the second run's. Both runs went through the agent board as backfill on one GPU, shared with an accuracy evaluation. ptxas 13.3.73 and 12.9.86 (`sm_103a`, `nvcc -O3`). Outputs, binaries and full SASS are hashed in [sha256.txt](sha256.txt); the binaries and SASS are kept on the node.

**Caveats.**
- One machine, one CTA, K-major, unswizzled, no negation.
- A and B always of one type; mixed types are not run.
- No E5M2 infinity or NaN operand; one subnormal vector per type.
- The block-scaled kind `kind::mxf8f6f4` with these types is not run.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends T324 and [T1571](../T1571/README.md) (E4M3) to `kind::f8f6f4`'s other element types.
