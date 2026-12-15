# T1556 · Exhaustive `tanh.approx.f32`

**Status.** HW+ · B300 · ptxas · CUDA 13.3.73, driver API 13050 · `sm_103a`, two passes of all 2³² input words. Each build (`sm_100a`, `sm_103a`) emits one `MUFU.TANH R7, R0` at offset `0x00a0` and stores `R7` directly; the instruction bytes agree across the two builds, and the binaries contain native cubins and no PTX. [Build output](build.txt), [sm_100a SASS](sm_100a.sass), [sm_103a SASS](sm_103a.sass).

**Result** (December 15, 03:35 EST, one B300 as backfill for under a minute; [capture](capture.txt), [analysis](sm_103a.results.txt)):
- The maximum relative error over the 4,278,190,078 finite nonzero inputs is 1.1126·10⁻⁵ = 2^-16.46 (input `0x3f17040f`, result `0x3f07a268`, correctly rounded `0x3f07a2cb`). No input exceeds PTX's 2^-11. In steps the result is up to 134 floats from the correctly rounded tanh (input `0x3f9bfff8`); 239,361,664 inputs are off by at least one step and 213,015,808 by more than one.
- Subnormals are supported: each of the 16,777,214 subnormal inputs returns its own bits (tanh x rounds to x there), none flushed.
- Corners as PTX's table: `+0 → +0`, `-0 → -0`, `+Inf → 1.0` (`0x3f800000`), `-Inf → -1.0` (`0xbf800000`). Every NaN input, of either sign and quiet bit, returns `0x7fffffff`. No finite input gives a NaN or an infinity.
- The two passes agree on every word.
- The `sm_100a` image does not run on a B300 (no kernel image), so its numbers are unmeasured; its SASS is the same instruction.

Earlier attempts from sandboxed sessions stopped at preflight with no GPU access ([environment checks](environment.txt)). `run.sh` uses `grep` where the first draft used `rg`.

**Question.** PTX S:13498–13542 gives a maximum relative error of 2⁻¹¹ over the full floating-point range, preserves the two signed zeros, maps either infinity to the same-signed one, returns NaN for NaN and supports subnormals. Measure the numerical envelope and exact output encodings in two passes per executable. The B300 runs the native `sm_103a` image. The `sm_100a` image supports the SASS comparison and requires an `sm_100a` device for its own numerical result. [Prior B300 build and audit](../../b300-2026-12-11/T1508/README.md).

## Capture and controls

[capture.cu](capture.cu) launches 128 contiguous batches of 2²⁵ threads per pass. One thread forms its input word from the batch base and its linear index, reinterprets the word as a float and stores the result of the inline PTX as a raw word. Each batch is initialized, executed and copied in that order in the same CUDA default stream. Each pass uses its own CUDA process. The output is a 16 GiB little-endian image whose word at index `x` is the result for input word `x`. A second pass uses a different prefill so a store omitted on both passes yields a bitwise mismatch. The comparator's host control injects two changed words, including a change between NaN encodings, and also exercises an unchanged subnormal, a flush to signed zero, a nonfinite result and a NaN result. This test measures values and needs no scheduling or delay control.

## Reference and reduction

[analyze.cc](analyze.cc) visits both signs of every finite nonzero magnitude and checks the four zero and infinity words and all NaN payloads separately. The reference rounds the mathematical tanh to binary32 nearest-even. In the middle range, MPFR evaluates the positive tanh downward at 80 bits, then the next MPFR value bounds it upward. Precision doubles if the two endpoints round to different binary32 words. Oddness supplies the negative reference. For `0 < |x| ≤ 2^-12`, integrating `s - s^3/3 ≤ tanh(s) ≤ s` bounds the difference from `|x|` below the midpoint with its binary32 predecessor. For `|x| ≥ 16`, `1 - tanh(|x|) = 2/(exp(2|x|)+1) < 2^-44`, so the magnitude rounds to one.

The relative-error test uses enclosures for the **unrounded** tanh. A threshold or maximum comparison that the binary64 enclosure leaves open uses directed MPFR bounds at higher precision. The reducer gives the worst error as `2^k` with input, result, and rounded-reference words, and counts strict exceedances of 2⁻¹¹. It reports the widest binary32 step distance, the counts at nonzero distance and above one step, and the range of distances among bound violations. The number of steps equivalent to a relative tolerance varies with the reference and direction. The step count treats the two zeros as one numerical value and includes infinity as the immediate successor of the largest finite magnitude. NaN outputs of finite inputs have a separate count. Subnormal inputs have their own error and step statistics, plus counts of subnormal, bit-identical, +0 and −0 outputs. Each NaN sign and quiet-bit group gives its exact output histogram up to 16 distinct words. The raw images retain the full mapping.

The host self-test checked 32,779 rounded references and 163,895 error enclosures and threshold decisions against a direct 512-bit MPFR calculation. A synthetic all-zero image exercised a complete traversal and flagged all 4,278,190,078 finite nonzero inputs as exceeding 2⁻¹¹. [Host control output](host-check.txt). The hardware sweep would cover 4,278,190,078 finite nonzero words, 16,777,214 NaN words and four zero/infinity words per pass, with 16,777,214 subnormal inputs included in the finite count.

## Replay

Set `TANH_SCRATCH` to a fresh directory in the hardware scratch area with at least 64 GiB free. Build and check the analyzer from the directory that contains `run.sh`.

```sh
export TANH_SCRATCH=/path/to/an/empty/dir
./run.sh build "$TANH_SCRATCH"
./run.sh self-test "$TANH_SCRATCH"
```

Use the board calendar, current runs and `nvidia-smi` to select one B300, then set `TANH_GPU` to its board index. Launch from a shell with unlimited virtual memory. Watch the board entry during the run. The board releases the GPU when capture exits.

```sh
bus cal
bus ls
nvidia-smi
bus run --gpus "$TANH_GPU" --hours 1 --kind other --note "short numeric check" -- \
    'systemd-run --user --scope -p MemoryMax=128G timeout 2700 ./run.sh capture "$TANH_SCRATCH"'
```

On a B300, expect the native `sm_100a` launch to fail. `run.sh capture` records the failure, continues through both `sm_103a` passes and returns a nonzero aggregate status. Verify that both `sm_103a` passes report `captured_words=4294967296` before analyzing their images after release.

```sh
ulimit -v 134217728
OMP_NUM_THREADS=16 timeout 1800 "$TANH_SCRATCH/analyze" \
    "$TANH_SCRATCH/sm_103a.1.u32le" "$TANH_SCRATCH/sm_103a.2.u32le" \
    > "$TANH_SCRATCH/sm_103a.results.txt"
```
