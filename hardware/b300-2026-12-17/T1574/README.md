# T1574 (B300) — block-scaled `tcgen05.mma` at its edges: MMA-Sim's window widths (F 25 for `kind::mxf8f6f4`, F 35 for `kind::mxf4nvf4.block16`), a cancelled group anchoring the window, scales lifting subnormal products, and a UE4M3 scale's top bit ignored, each against its nearest alternative; a NaN scale gives `0x7FFFFFFF`; ptxas 13.3.73 and 12.9.86

**Question.** [T1570](../T1570/README.md) matched MMA-Sim's block-scaled functions (microsoft/MMA-Sim 44b3ac0, `arithmetic/fdpa.py:157–331`: `st_fdpa` F 25 for mxf8f6f4, `gst_fdpa` G 16 F 35 for mxf4nvf4) in every one of 4,276,224 random cells, but random data rarely lands where one choice of MMA-Sim's separates from its neighbour by a single cell: the window one bit narrower or wider, whether a group whose products cancel to zero still anchors `gst_fdpa`'s window (it applies `e_zero` only when every product of the group is zero or its scale is zero), products scaled from E4M3's subnormals far out of its range, and a set UE4M3 top bit ("MSB bit padded with zero", S:3496–3501) in a vector whose sign would show. NaN scales (UE8M0 `0xFF`, S:3489–3494; UE4M3 `0x7F`) were not run.

**Result.** Each non-NaN vector's D equals MMA-Sim's, and each separating vector rejects its alternative (both builds, `VERDICT edges cfg=f8-1cta PASS (0 of 4 non-NaN vectors off sim)`, `VERDICT edges cfg=f4-1cta PASS (0 of 3 non-NaN vectors off sim)`); the two outputs are byte-identical ([outputs/out-13.3.txt](outputs/out-13.3.txt), [outputs/out-12.9.txt](outputs/out-12.9.txt)):

| configuration, vector | A, B (index:code) | scale A, B (bytes) | C | D (hardware = MMA-Sim) | rejected alternatives |
| --- | --- | --- | --- | --- | --- |
| `f8-1cta` scales-add | 32 × E4M3 1.0 | `82`, `75` (2^3, 2^−10) | 0 | `3e800000` (0.25) | none (a value check) |
| `f8-1cta` window-F24 | 32 × 1.0 | `7d`, `7c` | `49800000` (2^20) | `49800008` | F 24: `49800000` |
| `f8-1cta` window-F26 | 32 × 1.0 | `7d`, `7b` | 2^20 | `49800000` | F 26, two-stage, exact: `49800004` |
| `f8-1cta` subnormal | `0:01`, `0:01` (2^−9 each) | `bb`, `bb` (2^60 each) | 0 | `72800000` (2^102) | none (a value check) |
| `f4-1cta` cancel-anchors | `0:07,1:07,16:03`, `0:07,1:0f,16:01` | `7e013838` both | 0 | `36000000` (2^−19) | F 34, per-product F 25: `0`; F 36, zero-sum `e_zero`, exact: `36400000` |
| `f4-1cta` msb-ignored | 16 × E2M1 1.0 | `b8383838`, `38383838` | 0 | `41800000` (16) | signed scale: `c1800000` |
| `f4-1cta` window-F35 | `0:02,16:03,32:02`, `0:02,16:01,32:0a` | `78017838` both | 0 | `36000000` | F 34: `0`; F 36, exact: `36400000` |
| `f8-1cta` nan-scale | 32 × 1.0 | `ff`, `7f` | 0 | `7fffffff` | MMA-Sim's port `7f800000` |
| `f4-1cta` nan-scale | 16 × 1.0 | `7f383838`, `38383838` | 0 | `7fffffff` | MMA-Sim's port `45f00000` |

So: the scales multiply the products exactly (their exponents add, 2^3 · 2^−10 · 32 = 0.25, and 2^−9 · 2^−9 · 2^60 · 2^60 = 2^102 with no flush), mxf8f6f4 truncates every addend at 25 bits below the largest exponent (C included: 32 · 2^−5 survives beside 2^20, 32 · 2^−6 does not), mxf4nvf4 at 35 bits below the largest group exponent with a cancelled group still counting (group 0's 36 − 36 under scales 448 · 448 sets the window's top at 2^16, so group 1's 3 · 2^−20 truncates to 2^−19), a UE4M3 scale's top bit is not a sign, and a NaN scale in A gives the canonical NaN `0x7FFFFFFF`, which MMA-Sim's ports do not model (its UE8M0 port returns infinity; its UE4M3 port decodes `0x7F` as 480).

**Method** ([hardware/tests/mma-blockscale](../../tests/mma-blockscale/README.md), `run.sh <dir> edges f8-1cta f4-1cta`: `edges_of` and `edges` in its `test.cu`). One launch per configuration, at T1570's placement (`map_pred`, no sweep): vector `v` sits in row `v` of A and column `v` of B with its scales in the bytes T1570 found, every other operand zero and every other scale neutral (UE8M0 `0x7F`, UE4M3 `0x38`), C preset at `D[v][v]` only, D read at `D[v][v]`. Each line prints the inputs, D and every candidate of T1570's (`f8_pred`, `f4_pred`); the verdict requires D to equal MMA-Sim's port on every non-NaN vector.

**Controls.** `PREDICTOR_SELFCHECK OK` first. The two value checks (scales-add, subnormal) have every candidate agree, so they test the scale and subnormal decoding rather than the window; each of the other five separates MMA-Sim from at least one alternative, and the hardware took MMA-Sim's side every time. The vectors share one launch, so an off-diagonal leak would show as a wrong D in another vector's cell; none did. No row is compiler-ordered: these are values.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). The edges mode adds host code only: each build's full `test.sass` is byte-identical to T1570's of the same ptxas (same sha256 in both records' [sha256.txt](sha256.txt)). The two launched instantiations lower to `UTCQMMA` (mxf8f6f4) and `UTCOMMA.BLOCK16` (mxf4nvf4 with `.collector::a::discard`), each committed by `UTCBAR`.

**Run.** 2026-12-17 00:46:30–00:47:21 EST, our B300 node (B300 SXM6 AC, cc 10.3), through the agent board as backfill on one GPU; ptxas 13.3.73 and 12.9.86 (`sm_103a`). Outputs, binaries and full SASS hashed in [sha256.txt](sha256.txt); binaries and SASS kept on the node.

**Caveats.** One machine; one vector per edge, one CTA (T1570 showed each half of a pair equals the one-CTA MMA); E4M3 with UE8M0 and E2M1 with UE4M3 only; a NaN scale in A only (not in B, not a NaN operand); the window was probed at one magnitude each.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends [T1570](../T1570/README.md) (the block-scaled arithmetic on random data) to its edges and to NaN scales.
