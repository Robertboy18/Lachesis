# mma-sync-edges

**What it tests.** Four `mma.sync` behaviours that B300 R2 (f32 accumulators, normal inputs), T007 and T008 (`tcgen05`) left open. f32 overflow before cancellation (L227) is left to test T017. PTX leaves them unspecified: "accumulation order, rounding and handling of subnormal inputs" (S:34253–34277), and the tf32 layout (S:3458–3464). Each probe sets one output, D[0][0]. Each runs in two K-slot placements and prints the result beside four predictors:
- *mma-sim*: MMA-Sim's Blackwell `mma.sync` (Xie et al., arXiv 2511.10909). It is re-implemented on the host from the code pinned in D025 `evidence/mma-sim-nv_sim.py` and `mma-sim-arithmetic.md`: 25-bit aligned truncation, subnormals at their format's minimum normal exponent, tf32 inputs truncated to 10 mantissa bits, RZ to f32 or RNE to f16.
- *exactRN*, *exactRZ*: the exact sum rounded once.
- *seqRN*: IEEE accumulation in K order.

**Meanings separated** (only fixed, bit-exact readings can be rejected; "all bits" readings cannot):

| # | probe | MMA-Sim | alternative outcome | designs a deviation from MMA-Sim rejects | corpus use |
|---|---|---|---|---|---|
| 0–1 | f16 D: C=±1 ± 1.5·2⁻¹¹ | ±(1+2⁻¹⁰) (RNE) | ±1 (RZ to f16) | all that name RNE for f16 D: D114 `6-values.md:16`, D117 `values.md:18`, D120 meta `mma_numerics`, D122 `02-values.md:28`, D127 `values.md:23`, D128 `values.md:17`, D129 (L020/L041) | `c47-ampere-streamk` (128 `…f16.f16.f16.f16` sites) |
| 2 | f16 D: 1+2⁻¹¹+2⁻²⁵ (L041) | 1+2⁻¹⁰ | 1 (narrower window, or f16 accumulation) | D114, D117, D120, D128, D129 (F = 25); D122's union admits it (IEEE nodes at ≥ half precision, S:34259–34260) | same |
| 3 | f16 D: 1+2⁻¹¹+2⁻²⁶ | 1 | 1+2⁻¹⁰ (wider than 25 bits) | D114, D117, D120, D129 (F = 25 exactly); D128 and D122 allow F ≥ 25 | same |
| 4 | f16 D: 16·256² (L215) | +inf | 0x7bff (saturation) | every design adopting L215's infinity (D114, D117, D122's RNE branch, D128) | same |
| 5 | f16 D: 1.5·2⁻²⁵ | 2⁻²⁴ (subnormal kept) | 0 (output flush) | all RNE-to-f16 readings | same |
| 6 | f16 in: 2⁻²⁰ (subnormal) × 2¹⁵ (L250) | 2⁻⁵ (kept) | 0 (flushed) | flush rejects D120, D128 and D129 (MMA-Sim keeps); "kept" lets D114 `6-values.md:16` and D117 `values.md:18` drop their flush branch | — |
| 7–9 | f16, bf16 and tf32 in: subnormal × big + tiny normal product | 2⁻⁹+2⁻²⁴ / 2⁻³⁰+2⁻⁵¹ (window anchored at the subnormal's minimum-normal exponent) | 2⁻⁹+1.5·2⁻²⁴ / 2⁻³⁰+1.5·2⁻⁵¹ (anchored at the true magnitude); 1.5·2⁻²⁴ / 1.5·2⁻⁵¹ (flushed) | the anchored-at-true-magnitude result rejects MMA-Sim's raw tags, which D122 `02-values.md:27` writes in explicitly ("these raw tags matter"); D122's IEEE branches still admit it, D114, D117, D120 and D128 do not | — |
| 10–13 | tf32 register holding f32 1+2⁻¹¹+2⁻²⁰ (and a tie, B operand, negative) | ±1 (low 13 bits ignored) | 1+2⁻¹⁰ (rounded) or the full value | rounding or full value rejects D114, D117, D120 and D128; truncation gives D122 `02-values.md:11` and D129 (L097) a concrete codec in place of an abstract "at least 10 bits" value | `c59-ampere-conv` feeds raw f32 registers to `…tf32.tf32…` (64 sites, no `cvt.rna`) |

**Two more lines (conversion).** `cvt.rna.tf32.f32` output bits for six inputs (ties, a subnormal, a sticky bit), each also fed back as an MMA operand × 1. This shows whether the conversion writes f32 bits rounded away from zero to 10 mantissa bits with the low 13 bits cleared, and whether `mma` reads back the converted value unchanged. D122 and D129 need exactly that link (`02-values.md:11`).

**How to read the output.** `layout-check` must show 0 mismatches for all four forms (the R2 fragment layout); otherwise `VERDICT SETUP_FAILED`. Each probe row prints the result bits, then `=` beside each predictor it equals. `SUMMARY` lists the probe numbers whose result differs from MMA-Sim; look those rows up in the table above. `[other outputs nonzero]` flags a layout or isolation fault. `VERDICT ALL_MATCH_MMA_SIM` supports narrowing every MMA relation to MMA-Sim's function on these domains (f16 D, subnormal inputs, tf32 decode). That is the simpler and stronger reading. It also lets D114 and D117 drop the flush branch, and D122 drop its abstract tf32 codec and the IEEE branches that only serve these cases.

**Control.** The layout self-check (small integers, exact under every datapath) and R2's measured rows (same harness shape) anchor the harness. Each probe's own predictors differ, so a single run separates them. No stress is needed: the datapath is deterministic. Each probe in two K placements guards against a slot-dependent path.

**Limits.**
- `mma.sync` only. `tcgen05` and e4m3/e5m2 kinds are in the companion proposal `tcgen05-group2-f8-chain`.
- NaN payloads and infinite inputs are not probed: PTX leaves single-precision NaN payloads unspecified, and designs already take any NaN.
- Build: `nvcc -O3 -arch=sm_103a test.cu`. It runs in under a second.
