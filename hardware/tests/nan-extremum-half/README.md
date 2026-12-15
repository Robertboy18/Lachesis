# NaN-extremum on the half formats

PTX says `min`/`max` with `.NaN` returns "canonical NaN" if either input is NaN (S:12406, S:12538 for f32; S:14180–14412 for `.f16`, `.f16x2`, `.bf16`, `.bf16x2`) and names no encoding. The records fix `.f32`'s as `0x7fffffff` (T1112, T1168); nothing records the half formats. This probe records them on the B300.

```sh
CUDA_VISIBLE_DEVICES=<allocated-B300> OUT=/path/to/new-output hardware/tests/nan-extremum-half/run.sh
OUT=/path/to/new-cpu-output hardware/tests/nan-extremum-half/run.sh --cpu-dry-run
```

`CUDA_ROOT` defaults to `/usr/local/cuda-13.3`; `ptxas -O3 -arch=sm_103a` assembles `kernel.ptx`. `BUILD_TIMEOUT` and `RUN_TIMEOUT` default to 180 and 120 seconds. The GPU run builds a driver-API host, assembles, dumps SASS with `cuobjdump -sass`, runs `audit.py`, launches one kernel per instruction over its case array (128 threads per block), and classifies with `report.py classify`. The exit status is nonzero if the SASS audit or any control fails. The CPU dry run needs Python 3, a C++17 compiler and GNU `timeout`, but no CUDA; on a macOS host whose default SDK fails to link, set `SDKROOT` to a working one.

## Files

- `cases.py` is the instruction table, the deterministic case generator (`cases.py inputs FILE`) and the PTX generator (`cases.py ptx FILE`). `reference.json` pins the sha256 of the generated `inputs.bin` and `kernel.ptx` and the case counts; `report.py seal` rewrites it.
- `kernel.ptx` (generated, `.version 8.8`, `.target sm_103a`) holds one kernel `k_<name>` per instruction. Operands are loaded from global memory with `ld.global` (16 bits for scalar halves, 32 for packed and f32), so ptxas cannot fold them. The result is stored as one 32-bit word: a scalar half zero-extended, a packed result raw. Half operands are `.b16` registers, packed ones `.b32`.
- `harness.cpp` reads `inputs.bin`, launches each kernel, writes the raw result words to `actual.bin`. With `-DNAN_CPU_ONLY` it only parses the inputs and checks an output file's size.
- `audit.py` checks the SASS: per kernel exactly one `HMNMX2`/`HMNMX`/`FMNMX`, with the NAN modifier iff `.NaN`, FTZ iff `.ftz`, BF16 iff bf16, selector `PT` (min) or `!PT` (max), register operands only, at least two `LDG` before it and an `STG` after. A kernel with another shape is `UNDECIDED`: read `kernel.sass` and decide by hand. The SASS spelling above is an expectation from the sm_80+ SASS conventions, not yet seen on sm_103a.
- `report.py` classifies.

## Cases

Each format has its NaNs: both signs, and six payloads (quiet and signaling; smallest, a middle one, largest of each): f16 fractions `0001 00aa 01ff 0200 02aa 03ff`, bf16 `01 15 3f 40 55 7f`, f32 `000001 155555 3fffff 400000 555555 7fffff`. Finite others: 1.0, -2.5, smallest and largest subnormal, +0, -0, +inf, -inf, largest finite.

| Instructions | Cases | What they distinguish |
| --- | --- | --- |
| scalar `min`/`max` `.NaN` `.f16`/`.bf16`, `min.ftz.NaN.f16` (441 each) | each NaN (12) against each finite (9), NaN in operand a and in operand b (216); every NaN with every NaN (144); every finite pair (81) | H1, H2, H3 by payload, sign, quiet or signaling, and operand position; the finite pairs prove the instruction is an extremum |
| packed `.f16x2`/`.bf16x2` `.NaN`, `min.ftz.NaN.f16x2` (2,646 each) | each scalar case above in lane 0 and in lane 1, the other lane holding finite values (1.0 and -2.5; +0 and +inf) or NaNs (quiet positive minimum payload and signaling negative minimum payload) | whether a lane's result depends on the other lane; with the scalar rows, whether scalar and packed agree |
| controls `min.NaN.f32`, `max.NaN.f32` | the f32 analogues | `0x7fffffff` in every NaN case validates harness and reading (T1112, T1168) |
| controls plain `min.f16`, plain `max.bf16x2` | the same case sets without `.NaN` | with one NaN the other operand's bits come back (a failure is a control failure); with two NaNs the results are only recorded |
| folded variants `fold_<name>` of every `.NaN` instruction above, f32 controls included (16 cases each, 32 packed) | one thread, straight line, operands as constants: f32 as immediates in the instruction itself (`max.NaN.f32 %z, 0f7FC00001, 0f3F800000;`), halves and packed through `mov.b16`/`mov.b32` of a constant just before it. Eight NaNs (signaling and quiet, both signs, two payloads each) beside 1.0, in either position; packed in each lane with 1.0 in the other | the word a compile-time-folded `.NaN` extremum gives, against the run-time one (f32 run-time `0x7fffffff`, T1112) |

## Reading the report

`report.results` has, per NaN-modifier instruction, a `VERDICT` line:

- `H1 fixed 0x7fff`: one fixed word, positive, all exponent and fraction bits set, as the f32 word suggests and as T983 found for half conversions.
- `H2 fixed 0x....`: another single word, with its sign and, if it is `0x7e00` (f16) or `0x7fc0` (bf16), the label "canonical quiet NaN".
- `H3 N distinct words (...)`: not one word. The parenthesis counts the NaN lanes whose result equals a NaN input, equals one with the quiet bit set, or has the sign bit; for packed forms, how many lane-input groups give different results under different other lanes (nonzero: the lane depends on its neighbor).

`FOLDED <name>` lines (only if the folded kernels ran) print the folded NaN words with the same H1/H2/H3 classification, then the run-time verdict of the same instruction, and `agree yes` if every folded NaN lane's word is among the run-time words for that same lane input (`NO` otherwise, with the count); `FOLD SUMMARY` counts agreeing instructions per format. A folded difference is a finding about ptxas's folder, not a control failure. `audit.py` marks each `k_fold_*` kernel `FOLDED` (no min/max instruction left, constants stored) or `COMPUTED` (the instruction survived, so that kernel did not test folding); neither fails the audit, but read a fold line as folding only where it says FOLDED.

`AGREE` lines compare each scalar instruction with its packed twin, case by case; `SUMMARY` gives per format whether all instructions agree. `CONTROL` lines print the f32 and plain controls; any `CONTROL FAIL` voids the run (`CONTROLS FAIL`, exit 1). The two-NaN plain results are recorded, not judged. A verdict is only evidence once `audit.results` ends `AUDIT PASS`. Keep `OUT` as the record (`inputs.bin`, `kernel.ptx`, `kernel.sass`, `actual.bin`, `report.results`, `ptxas.version`).

## CPU dry run

`--cpu-dry-run` regenerates the inputs and kernels, compares their hashes with `reference.json`, builds the host in CPU mode and parses the inputs, then feeds `report.py` seven synthetic outputs from a model: `H1`, `H2` (`0x7e00`/`0x7fc0`), `H3` (the first NaN operand with the quiet bit set), `H3lane` (`0x7fff`, but `0x7e00` when the other lane holds a NaN; scalar stays H1), `badctl` (f32 returns `0x7fc00000`) and `badplain` (plain forms return a NaN) and `folddiff` (run-time `0x7fff` but folded `0x7e00`/`0x7fc0`/`0x7fc00000`, so every folded instruction must read `agree NO`); in the other modes the folded kernels agree with the run time. Each must be classified as named, the last two as control failures. It tests the classifier only; it says nothing about hardware.

## Recorded run

[T1459](../../b300-2026-11-29/T1459/README.md): the B300 under ptxas 13.3.73, November 29.
