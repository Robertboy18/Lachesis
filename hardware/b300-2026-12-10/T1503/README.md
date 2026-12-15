# T1503 (B300): the proved two-slot mbarrier ring sums every round right in every launch; the twin whose reader arrives before it loads reads the refill once warps other than the producer's are delayed; the parity-flipped twin hangs: right copy HW0, twins HW+

**Question.** `Lachesis/Tests/RingKernel.lean` proves its `text` for one CTA of 2 to 1,024 threads and every round count `n`: thread 0 fills slot `r % 2` with `r` for `r < n`, waiting `empty[r % 2]`, arriving on `full[r % 2]`; every other thread waits `full`, loads the slot, adds it and arrives on `empty`, and at the end stores its sum (`RingKernelExec.output`: reader `t` stores `(0 + … + n−1) mod 2^32` at `out + 4t`; `ends`, `no_fault`, `defined`). Does the machine ever give another sum? Of its `expect bad` litmus twins (`litmus/mbarrier/ring-kernel-*`), which fail on the machine?

**Program** (`hardware/tests/toy-kernels/`). `ptx/ring.ptx` is the text, unchanged; `ptx/lit-*.ptx` the litmus programs as their files state them (`extract.py`: block 2, two or three rounds, `out` a module global); `ptx/twin-*.ptx` each litmus twin's difference from its right litmus copy applied to the text, so it runs at any block and round count (`twins.py`); `-delay<D>` adds a `%clock64` spin of D cycles before the reader's load in every thread, `-warpdelay<D>` one of `D × (%tid.x >> 5)` cycles, so warp 0 (the producer's warp) does not spin. Before each launch the harness's `poison` kernel fills every SM's shared memory with `0xDEADBEEF`; the output words start as `0xDEADBEEF` and word 0 must stay so. Harness and calibration: T1501.

**Runs.** December 10, 16:16–16:43 EST, GPU 0 (driver 620.70.10), backfill beside other users' processes. The text has three SASS under ptxas 13.0–13.3 (13.0 and 13.1 alike, 13.2, 13.3): the sweep ran on 13.3, 13.0 and 13.2 builds, the soak and the delayed twins on 13.3, the litmus forms on 13.3 and 13.0. 12.9 refuses `.version 9.0`.

**Result.**

| Program | Launches | Checked words | Wrong words |
|---|---|---|---|
| `ring` (the proved text): blocks 2, 3, 33, 128, 257, 1000, 1024; `n` 0, 1, 2, 3, 7, 64, 1,000, 100,000 (10.0M rounds at block 2 in one row) | 3,481,045 (84,900 beside the flood) | 781,686,495 | 0 |
| `ring-warpdelay2000`, `-warpdelay20000` (the text, warps 1 and up delayed: control) | 14,200 | 2,896,800 | 0 |
| `lit-ring-kernel-two-rounds`, `-three-rounds` (the right litmus copies) | 20,000 | 20,000 | 0 |
| `relaxed-full-arrive`, `three-rounds-relaxed-empty-arrive` (litmus forms and the text's twins, blocks 2–1,024, `n` to 1,000) | 348,000 | 86,956,000 | 0 |
| `three-rounds-reader-arrives-before-load` (litmus form and twin, blocks 2–1,024) | 174,000 | 43,478,000 | 0 |
| … with every reader's load delayed 200 to 200,000 cycles | 334,600 | 87,017,400 | 0 |
| … with readers in warps 1 and up delayed 2,000 × warp cycles | 8,000 (blocks 33, 64, 1,024; `n` 3, 64) | 2,370,000 | 2,113,968 |
| … delayed 20,000 × warp cycles | 6,200 | 526,800 | 328,400 |
| `lit-ring-kernel-reader-parity-flipped` (block 2, two rounds) | 1 | — | hung: the first launch never finished (watchdog, 10 s) |
| `lit-ring-kernel-no-barrier-after-init` (block 2, two rounds; GPU 3, 17:40, no one else on it) | 2,000 | 2,000 | 0 |

The wrong sums are the refill's: at `n = 3` every delayed reader stored 5 (round 0 read 2), at `n = 64` 2,140 (rounds 0–61 read `r + 2`) in 63,904 of 64,000 words, 2,138 in 96.

**SASS** (`sass-excerpts.txt`). The producer's `STS` then `SYNCS.ARRIVE.TRANS64.A1T0` on `full`, and the reader's `LDS` then `SYNCS.ARRIVE.TRANS64.A1T0` on `empty`: neither arrive waits on any scoreboard (decoded control bits: wait mask 0; the `LDS` result's barrier is awaited only by the later add), in every build. The relaxed-arrive twins are the right copy's instructions under every ptxas (`.release` and `.relaxed` arrives are the same `SYNCS.ARRIVE`). In the reader-arrives-before-load twin the arrive precedes the `LDS`, and the spin stays between them.

**What it shows and what it cannot.** No launch of the proved text summed wrong (HW0; the warp-delayed twin fired in the same harness the same hour, its control at 0): the machine keeps each thread's shared store or load before its later arrive, which the code leaves to it. The reader-arrives-before-load race is real on the machine (HW+): the producer refills the slot between the reader's arrive and its load, but only when the delayed reader is not in the producer's warp; a spinning warp-mate holds the producer (block 2, and warp 0's readers at block 33), so every-thread delays up to 200,000 cycles never showed it. The relaxed-arrive twins are hidden by ptxas (the same code as the right copy). The reader-parity-flipped twin, `expect bad` as a race, hung at once: its reader passes both fresh barriers at parity 1, arrives on `empty[0]` and completes its phase 0 before the producer's first wait on `empty[0]` at parity 1, which then names the current phase; a hang is bad as well. This hang ran on the shared GPU: I had judged the twin race-only. The watchdog ended its process; the other processes on GPU 0 were present before and after. `no-barrier-after-init` ran last, as its litmus file states it, on GPU 3 with no one else on it (each row in its own process under a 5 s watchdog; `outputs/hang/`, the set for programs that might hang): 0 of 2,000, hidden by ptxas, since every build puts thread 0's inits inside `BSSY.RECONVERGENT`/`BSYNC.RECONVERGENT`, so at block 2 thread 1 waits only after them. Not run, as hanging copies beyond the two the task allows (this parity-flipped twin and T1501's `bar-skip`): `full-count-two` and `producer-waits-current-phase` (certain hangs), `three-rounds-producer-skips-empty-wait` (likely: the producer's path has no blocking wait, so `full[0]` can complete phases 0 and 1 before the reader polls parity 0), and the parity-flipped twin at other blocks.

**Caveats.** One B300, shared and time-sliced. Two block-1,024 rows at 20,000 × warp cycles first stopped on the per-batch watchdog only because 512 launches of about 20 ms exceed 10 s; rerun at 16 launches per batch they finished (in the table).

**Files.** `ptx/`, `outputs/<set>/<ptxas>/<row>.txt`, `outputs/summary.txt`, `sass-excerpts.txt`, `sha256.txt`.
