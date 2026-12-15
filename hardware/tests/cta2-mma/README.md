# cta2-mma — where the paired `tcgen05.mma.cta_group::2` writes its accumulator

`pair_mma_layout.cu` runs one cluster of two CTAs (ranks 0 = even, 1 = odd), 128
threads each, and finds, cell by cell, where a `tcgen05.mma.cta_group::2.kind::f16`
leaves its f32 accumulator `D` in each CTA's Tensor Memory. It is the harness
behind [T1544](../../b300-2026-10-17/T1544/README.md) (the October 17 B300 run).

## What one launch does

Each CTA:
- allocates all 512 Tensor Memory columns with `tcgen05.alloc.cta_group::2` (FA4's
  spelling) and fills them with a sentinel `0xDEADBEEF`;
- writes its own half of `A` (`M/2` rows) and of `B` (`N/2` columns) into its
  shared memory, or, in the `[a-tmem]` (TS) forms, its `A` half into its own
  Tensor Memory by `tcTmemACell`;
- **labels** the operands so each product is self-identifying: `A` row with local
  index `r` in CTA `c` is `i = c·M/2 + r`; `B` column with local index `n` is
  `j = c·N/2 + n`; the operand values are chosen so the one-MMA product is
  `D[i][j] = i + 256·j`, and the chained forms (8 MMAs over K = 128) give
  `36·(i + 256·j)`. Shared memory outside the operand cells holds a **decoy**
  `0.25`, so a product read from the wrong place is a non-integer (caught as
  "junk"). A cell never written keeps the sentinel.

The issuer CTA's thread 0 issues the pair MMA(s) and commits with
`tcgen05.commit.cta_group::2.…multicast::cluster` on a barrier at the same offset
in both CTAs; each CTA waits on its own barrier, then reads every lane and column
of its Tensor Memory with `tcgen05.ld.32x32b.x8`. The host decodes every cell,
divides by the chain/accumulate scale, and checks it against a predicted
placement, counting matches, mismatches, non-integer junk, out-of-range values,
and any product cell missing or duplicated across the full `M×N` grid. One mode
runs per process, so a fault in one cannot spoil another. `VERDICT mode m PASS`
means the prediction held in both CTAs and the whole product is present exactly
once.

## The two placements the run confirms

- **M = 256** (one row per lane): CTA `c`, lane `L`, column `d + n` holds
  `D[128·c + L][n]`, for `n < N` and `d` the accumulator's base column. Each CTA
  holds its own 128 rows across the full `N` columns.
- **M = 128** (CUTLASS's 2SM "2×2" atom, `M_MMA = 64`): CTA `c`, lane `m + 64·h`,
  column `d + n` holds `D[64·c + m][n + h·N/2]`, for `m < 64`, `h ∈ {0,1}`,
  `n < N/2`. Each CTA holds 64 rows; lanes 0–63 (`h = 0`) hold the low `N/2`
  columns, lanes 64–127 (`h = 1`) the high `N/2`.

## Modes

Twelve modes vary the operand sources, shape, descriptor placement, accumulator
column, issuer, accumulation, and FA4's two production MMA forms; the full table
and per-mode results are in the record. `swz` selects the shared layout
(0 canonical K-major, 1 FA4 QK K-major 128-B-swizzled, 2 FA4 PV N-major
128-B-swizzled); `ts` reads `A` from Tensor Memory; `chain` runs 8 MMAs over
K = 128. The `idesc` is built from PTX Table 51 at run time from `M`, `N` and the
transpose bit, never hand-typed.

## Rebuild and rerun

```sh
# one GPU taken through the agent-bus board; writes raw_m*.txt and out_m*.txt into $OUT
OUT=/path/to/some-dir TOOLCHAIN=/usr/local/cuda-13.3 ./run.sh
```

`run.sh` compiles with `nvcc -gencode arch=compute_103a,code=sm_103a` (tcgen05
needs the accelerated virtual arch) and runs modes 0–11. The October binary was
built with **ptxas 13.0.88**; its paired alloc / MMA / commit / dealloc lowering
is byte-identical under **ptxas 13.3.73** (record §SASS).

## Independent check

`verify.py` re-decodes the per-cell dumps (`raw_m*.txt`) without trusting the
binary's own `VERDICT`, confirms each mode against its placement map, and runs
negative controls: the M = 256 map must reject the M = 128 data and vice versa,
and a one-row shift of the map must reject the data. Run it on the record's
`outputs/`:

```sh
python3 -I verify.py /path/to/T1544/outputs/
```
