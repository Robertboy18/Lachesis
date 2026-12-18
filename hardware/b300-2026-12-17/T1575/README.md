# T1575 (B300) — in block-scaled `tcgen05.mma` `kind::mxf4nvf4.block16`, a group of zero products or under a zero scale does not anchor the window: C = 1.5 · 2^−40 survives beside each, as MMA-Sim's `gst_fdpa` says, and anchoring either at its scales' exponent fails; ptxas 13.3.73 and 12.9.86

**Question.** [T1574](../T1574/README.md) showed that a group whose products cancel to zero still sets the window's top at its scales' exponent. MMA-Sim's `gst_fdpa` (microsoft/MMA-Sim 44b3ac0, `arithmetic/fdpa.py:261–270`) makes two exceptions: a group whose products are all zero, and a group under a zero scale, take `e_zero` instead (`apply_e_zero`). The model reads both exceptions (`Numerics.Key.terms`). A fresh check found that no record decides either: random E2M1 data almost never gives sixteen zero products, and no fixed vector tested them.

**Result.** Both vectors give MMA-Sim's D, and each separates it from the alternative that anchors such a group (both builds, `VERDICT edges cfg=f4-1cta PASS (0 of 5 non-NaN vectors off sim)`). The five T1574 vectors gave T1574's values again (`VERDICT edges cfg=f8-1cta PASS (0 of 4 non-NaN vectors off sim)`). The two outputs are byte-identical ([outputs/out-13.3.txt](outputs/out-13.3.txt), [outputs/out-12.9.txt](outputs/out-12.9.txt)).

| configuration, vector | A, B (index:code) | scale A, B (bytes) | C | D (hardware = MMA-Sim) | rejected alternatives |
| --- | --- | --- | --- | --- | --- |
| `f4-1cta` zeroproducts | all zero | `7e383838` both (group 0: 448 · 448) | `2bc00000` (1.5 · 2^−40) | `2bc00000` | zero products anchor: `00000000` |
| `f4-1cta` zeroscale | `0:07`, `0:07` (6 · 6) | `00383838`, `7e383838` (group 0: 0 · 448) | `2bc00000` | `2bc00000` | zero scale anchors, zero products anchor: `00000000` |

So: a group anchors the window only when its products are not all zero and neither of its scales is zero. If group 0 anchored at its scales' exponent (16 for 448 · 448), the window would end at 2^−19 and C would truncate to 0. A zero-scale group anchored at its scales' exponent also cuts off C. In the zeroscale vector, groups 1 to 3 have zero products under unit scales, so anchoring those also gives 0.

**Method** ([hardware/tests/mma-blockscale](../../tests/mma-blockscale/README.md), `run.sh <dir> edges f8-1cta f4-1cta`: `edges_of` and `edges` in its `test.cu`). This record adds the two vectors to `edges_of(1)`, and the two alternatives `zeroproducts-anchor` and `zeroscale-anchor` to `f4_pred`, which drop the corresponding exception. Everything else is T1574's: one launch per configuration at T1570's placement; vector `v` in row `v` of A and column `v` of B with its scales in the bytes T1570 found; every other operand zero and every other scale neutral (UE4M3 `0x38`); C preset at `D[v][v]` only; D read at `D[v][v]`. The verdict requires D to equal MMA-Sim's port (`sim`) on every non-NaN vector. Lachesis decides the same two vectors (`Tests/Numerics.lean`, `anchors`).

**Controls.** `PREDICTOR_SELFCHECK OK` comes first. On T1574's vectors the new alternatives agree with `sim`, so they change nothing there. On the two new vectors every other candidate agrees with `sim`: they test only the anchoring exceptions. The six f4 vectors share one launch, so an off-diagonal leak would show as a wrong D in another vector's cell; none did.

**SASS** ([sass-excerpts.txt](sass-excerpts.txt)). Only host code changed. Each build's full `test.sass` is byte-identical to T1570's and T1574's under the same ptxas (the same sha256 in the three records' `sha256.txt`). The launched instantiations lower to `UTCQMMA` (mxf8f6f4) and `UTCOMMA.BLOCK16` (mxf4nvf4 with `.collector::a::discard`), each committed by `UTCBAR`.

**Run.** 2026-12-17, 02:32:32–02:33:24 EST, our B300 node (B300 SXM6 AC, cc 10.3). The run went through the agent board as backfill on one GPU, shared with an accuracy evaluation that used 99 of its 275 GB. ptxas 13.3.73 and 12.9.86 (`sm_103a`). Outputs, binaries and full SASS are hashed in [sha256.txt](sha256.txt); the binaries and SASS are kept on the node.

**Caveats.**
- One machine, one CTA, one vector per exception.
- One scale magnitude (448 · 448), with the zero scale in A only.
- `kind::mxf8f6f4` has no groups, so its zero products and zero scales are plain zero terms; this record does not test them separately.

Status: HW+ · B only · ptxas 13.3.73 and 12.9.86 · extends [T1574](../T1574/README.md) (the block-scaled arithmetic at its edges) to `gst_fdpa`'s two anchoring exceptions.
