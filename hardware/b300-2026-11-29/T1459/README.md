# T1459 (nan-extremum-half, B300) — `.NaN` min and max on f16 and bf16 return `0x7fff`

What word does `min.NaN` or `max.NaN` return on `.f16`, `.f16x2`, `.bf16` and `.bf16x2` when an input is NaN? PTX says the result is "canonical NaN" ([S:14207](../../../reference/ptx-isa-9.4.txt#L14207), [S:14323](../../../reference/ptx-isa-9.4.txt#L14323)) but gives an encoding only for f64 ([S:12837](../../../reference/ptx-isa-9.4.txt#L12837)); the f32 records fix `0x7fffffff` (T1112, T1168). The probe launches one kernel per instruction over every NaN of the format (both signs, quiet and signaling, three payloads each) against finite operands and other NaNs, in either operand position, scalar and in each lane of the packed forms, with the other lane finite or NaN. It also launches `min.ftz.NaN` on f16 and f16x2, the f32 `.NaN` controls, plain `min.f16` and `max.bf16x2` controls, and a constant-operand variant of each `.NaN` instruction that ptxas may fold. [Probe](../../tests/nan-extremum-half/README.md) · [Cases](../../tests/nan-extremum-half/cases.py) · [Classifier](../../tests/nan-extremum-half/report.py).

## Run

November 29, 2026, about 20:30 EST, by us, on one GPU of a node with eight NVIDIA B300 (compute mode Default, low load). The harness reported `NVIDIA B300 SXM6 AC (cc 10.3)`. The run used CUDA 13.3 (ptxas 13.3.73) and `ptxas -O3 -arch=sm_103a`. The GPU index, compute mode, load and time are our account and are not in the saved files. [Versions](out-run/ptxas.version) · [Launch log](out-run/launch.log) · [Run log](run.log).

```sh
CUDA_VISIBLE_DEVICES=<allocated-B300> OUT=<new-output> hardware/tests/nan-extremum-half/run.sh
```

The SASS audit passed: each of the 14 run-time kernels holds exactly one `HMNMX2` (`FMNMX` for f32) with `.NAN` iff the PTX has `.NaN`, `.FTZ` iff `.ftz`, `.BF16_V2` for bf16, selector `PT` for min and `!PT` for max, and register operands. In the ten `fold_` kernels of the half formats, the min/max instruction survived with the constants in registers (`COMPUTED`), so ptxas did not fold them; in the two f32 `fold_ctl` kernels no min/max instruction remained (`FOLDED`). [SASS](out-run/kernel.sass) · [PTX](out-run/kernel.ptx) · [Audit](out-run/audit.results).

## Rows and results

Each instruction ran 441 scalar or 2,646 packed cases; the folded variants ran 16 scalar or 32 packed. [Inputs](out-run/inputs.bin) · [Output words](out-run/actual.bin) · [Classification](out-run/classify.results) · [Report as run](out-run/report.results).

| Instructions | NaN lanes | Result |
| --- | ---: | --- |
| `min`/`max` `.NaN` `.f16`, `.bf16`; `min.ftz.NaN.f16` (5 scalar) | 360 each | `0x7fff` in every lane |
| `min`/`max` `.NaN` `.f16x2`, `.bf16x2`; `min.ftz.NaN.f16x2` (5 packed) | 3,042 each | `0x7fff` in every lane, whatever the other lane held |
| `min`/`max` `.NaN` `.f32` controls | | `0x7fffffff` in every NaN case |

Every `.NaN` half-format lane with a NaN input gave `0x7fff`, whatever the NaN's sign, payload or quiet bit and whichever operand held it, for f16 and bf16, scalar and packed, `.ftz` included (17,010 lanes in all, one word). Scalar results equalled the packed ones in all 360 scalar NaN cases of each of the five pairs. Folded variants agreed with the run-time results in all 10 half-format instructions (16 or 32 NaN lanes each, 0 differing) and in both f32 controls, though the half-format kernels were not folded by ptxas (above). Plain `min.f16` returned the other operand in all 216 one-NaN lanes and `0x7fff` in all 144 two-NaN lanes. Plain `max.bf16x2` did so in all 1,296 one-NaN lanes and gave `0x7fff` in all 1,746 two-NaN lanes.

```text
SUMMARY f16: every NaN-modifier instruction gives H1, 0x7fff
SUMMARY bf16: every NaN-modifier instruction gives H1, 0x7fff
CONTROLS PASS
```

The run's own `report.py` printed `CONTROLS FAIL` ([report as run](out-run/report.results)): 16 finite lanes of `min.ftz.NaN.f16` and 96 of `min.ftz.NaN.f16x2` did not return an operand. Each of the 112 has a subnormal operand and equals the minimum after `.ftz` flushes subnormal inputs to the zero of their sign ([S:14268](../../../reference/ptx-isa-9.4.txt#L14268): "min.ftz.{f16, f16x2} flushes subnormal inputs and results to sign-preserving zero"). The expectation in that version of `report.py` was wrong, not the hardware. The probe's `report.py` now flushes the operands of `.ftz` cases first, and classifying the saved run with it gives `CONTROLS PASS` ([classification](out-run/classify.results)); no other line differs from the report as run.

## Scope

One device type (sm_103a) and one CUDA version (13.3.73). PTX's text names the canonical NaN for these instructions ([S:12406](../../../reference/ptx-isa-9.4.txt#L12406), [S:12538](../../../reference/ptx-isa-9.4.txt#L12538), [S:14207](../../../reference/ptx-isa-9.4.txt#L14207), [S:14323](../../../reference/ptx-isa-9.4.txt#L14323)) but gives its encoding only for f64; this record is the evidence for the half-format encoding. The rows are for `min` and `max` with `.NaN` and for the cases the probe lists; other instructions that produce a canonical NaN, other devices and CUDA 13.4 are unmeasured. The folded variants were not folded for f16 and bf16 (the min/max instruction remained), so they show nothing about ptxas folding those formats.

## Saved-data recheck

Run from the repository root with Bash. It needs only Python 3 and this record.

```bash
set -euo pipefail
record=hardware/b300-2026-11-29/T1459
probe=hardware/tests/nan-extremum-half
timeout 180 python3 -B "$probe/report.py" classify "$record/out-run/inputs.bin" "$record/out-run/actual.bin" | cmp - "$record/out-run/classify.results"
timeout 180 python3 -B "$probe/audit.py" "$record/out-run/kernel.sass" | cmp - "$record/out-run/audit.results"
```

## Files

- [Run log](run.log) and the output files linked above, with the empty `host.build` and `ptxas.build` (no diagnostics).
- [SHA-256 hashes](sha256.txt) of every file here but the README, relative to this directory. The harness binary and the cubin are omitted; the cubin is `ptxas`'s output for `kernel.ptx`.
