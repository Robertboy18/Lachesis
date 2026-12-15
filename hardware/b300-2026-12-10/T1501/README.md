# T1501 (B300): the proved CTA-barrier hand-off reads its store in every launch; its twin without the barrier reads stale once the writer is delayed; the twin skipping the barrier, which the model says hangs, finishes: right copy HW0, twins HW+

**Question.** `Lachesis/Tests/BarHandoff.lean` proves its `text` for every one-dimensional block of one CTA: thread 0 stores 1 to a shared word `s`, every thread meets at `bar.sync 0`, thread 32 loads `s` and stores it through the pointer (`output`: the word ends as 1 when the block has more than 32 threads; `ends`, `no_fault`). Does the machine ever give anything else? Its twin `BarHandoffTwins.textNoBar` (the same text without `bar.sync 0`) is bad by a race: does the machine show it? Its twin `textSkip` (`@%p1 bar.sync 0`: thread 0 skips the barrier) hangs in the model (`skip_hang`: the other lanes of its warp and thread 32 wait forever, D-EX): does the machine hang?

**Program** (`hardware/tests/toy-kernels/`, its README). The texts extracted from the Lean files by `extract.py`, unchanged (`ptx/bar.ptx`, `ptx/bar-nobar.ptx`); `bar-nobar-delay<D>` adds a `%clock64` spin of D cycles before thread 0's store (`twins.py`), nothing else. Each launch is one CTA, preceded in its stream by the harness's `poison` kernel, which fills every SM's shared memory with `0xDEADBEEF`, so a load that misses the store reads the poison (calibrated by the `probe` rows: below). The output word starts as `0xDEADBEEF`. `--traffic 1` rows run a global load/store flood from every SM on another stream throughout.

**Runs.** December 10, 16:16–16:43 EST, GPU 0 (driver 620.70.10), backfill beside other users' processes. Built for `sm_103a` by ptxas 13.0 (V13.0.88), 13.1, 13.2 and 13.3 (V13.3.73); ptxas 12.9 refuses `.version 9.0`. `bar-skip` ran last, at 17:40 EST on GPU 3, which the board and `nvidia-smi` showed free of anyone else, each row in its own process under a 5 s watchdog (`outputs/hang/`: the set for programs that might hang). `bar` has one SASS under all four, so it ran from the 13.3 build (rows of other builds with identical SASS are skipped and say so).

**Result.**

| Program | Launches (block sizes) | Checked words | Wrong words |
|---|---|---|---|
| `bar` (the proved text) | 3,485,000 (1, 32, 33, 64, 256, 999, 1024; 85,000 beside the flood) | 3,485,000 | 0 |
| `bar-nobar` (the Lean twin) | 600,000 (33, 64, 1024) | 600,000 | 0 |
| `bar-nobar-delay200` | 40,000 (33; 13.3 and 13.0 builds) | 40,000 | 39,998 (`0xDEADBEEF`) |
| `bar-nobar-delay2000` | 40,000 (33) | 40,000 | 40,000 (`0xDEADBEEF`) |
| `bar-skip` (the Lean twin, GPU 3) | 4,000 (33, 1,024) | 4,000 | 0: every launch finished, thread 32 read 1 |
| `probe` (the poison's calibration) | 82,000, and 2,000 on GPU 3 after `bar-skip` | 336,000 | 340 read 0 where the poison was expected (none on GPU 3) |

Block sizes up to 32 check that the word stays `0xDEADBEEF` (no thread 32), as `output`'s premise `32 < B` leaves it.

**SASS** (`sass-excerpts.txt`). `bar`: thread 0's `STS`, then `BAR.SYNC.DEFER_BLOCKING 0x0`, then thread 32's `LDS` and `STG`; the barrier waits on no scoreboard of the store. `bar-skip` is the same with `@P0 BAR.SYNC.DEFER_BLOCKING 0x0`: warp 0 issues the barrier with lane 0's predicate off. `bar-nobar` is the same without the `BAR.SYNC`: warp 0's `STS` and warp 1's `LDS` are a few instructions from each warp's start and nothing orders them.

**What it shows and what it cannot.** No launch of the proved text read anything but 1 (HW0; the twin's delayed rows and `probe` fired on the same GPU the same hour, in other runs). The twin's race is real on the machine but hidden by timing as stated: warp 0 reaches its store before warp 1 reaches its load; a 200-cycle delay of the writer exposes it in all but 2 of 40,000 launches (HW+, as compiled by 13.3 and 13.0). `bar-skip` never hung: the B300 completes the barrier for a warp issuing it with one lane's predicate off, as if the whole warp arrived (PTX's barrier "marks warps' arrival", S:26702-26703), and thread 32 then reads 1. The model's hang is stricter than this machine, not unsound: `bar.sync` is `barrier.sync.aligned` (S:26755), and an aligned barrier in code the CTA's threads do not all take alike is undefined (S:26734-26737). The two-dimensional launch (`TwoD`) was not run: the two-dimensional block has no thread with `%tid.x = 32`, so nothing writes global memory and its two racing stores both write 1: nothing to observe.

**Caveats.** One B300, shared and time-sliced with other users' contexts. The poison missed in 340 of 82,000 probe launches' words (28 of 80,000 words without traffic in the 13.3 run, 312 of 2,000 beside the flood): those read 0, apparently shared memory cleared by a context switch; 0 is also never what the theorem predicts, so a stale load shows either way.

**Files.** `ptx/` (the programs as run), `outputs/<set>/<ptxas>/<row>.txt` (each row's command and output), `outputs/summary.txt` (`summarize.py`), `sass-excerpts.txt`, `sha256.txt`.
