# T1505 (B300): the proved bulk-copy hand-off gives every thread its source word in every launch; its relaxed-wait twin is the same machine code: right copy HW0, twin ptxas

**Question.** `Lachesis/Tests/CopyHandoff.lean` proves its `text` for one CTA of 1 to 1,024 threads (`output`, `defined`, `no_fault`, `no_hang`; that its runs exist is open): thread 0 initializes a count-1 mbarrier `flag`, all meet at `bar.sync 0`, thread 0 arrives with `expect_tx` 16 and issues a 16-byte `cp.async.bulk` from global `src` into shared `slot` completing on `flag`; every thread waits for phase 0 in a `try_wait.parity` loop, loads `slot`'s word `tid % 4` and stores it to `dst[tid]`. Does the machine give another word? Which `expect bad` twins (`litmus/async/copy-kernel-*`) fail on it?

**Program** (`hardware/tests/toy-kernels/`). `ptx/copy.ptx` is the text, unchanged. Each launch gets four new random source words (16-byte aligned), `dst` set to `0xDEADBEEF` words, and every SM's shared memory filled with `0xDEADBEEF` by the harness's `poison` kernel just before; so a load that misses the copy reads the poison or an older launch's words, never this launch's. `ptx/lit-*.ptx` are the litmus programs as their files state them (block 2, `src = {1, 2, 3, 4}`); `ptx/twin-copy-kernel-*.ptx` each twin's difference from the right litmus copy applied to the text (`twins.py`). `--traffic 1` rows run a global load/store flood from every SM throughout. Harness: T1501.

**Runs.** December 10, 16:16–16:37 EST, GPU 0 (driver 620.70.10), backfill beside other users' processes. The text has two SASS under ptxas 13.0–13.3 (13.0–13.2 alike, 13.3): the sweep ran on 13.3 and 13.0 builds, the soak on 13.3. 12.9 refuses `.version 9.0`. The litmus forms that can hang or fault ran last, from 13.3 builds, at 17:40 EST on GPU 3, which the board and `nvidia-smi` showed free of anyone else, each in its own process under a 5 s watchdog (`outputs/hang/`: the set for programs that might hang).

**Result.**

| Program | Launches (block sizes) | Checked words | Wrong words |
|---|---|---|---|
| `copy` (the proved text) | 4,715,000 (1, 2, 4, 32, 256, 999, 1,024; 115,000 beside the flood) | 811,185,000 | 0 |
| `lit-copy-kernel` (the right litmus copy) | 10,000 | 20,000 | 0 |
| `relaxed-wait` (litmus form, and the twin at blocks 2 and 1,024) | 810,000 | 410,420,000 | 0 |
| `lit-copy-kernel-no-wait` (GPU 3) | 2,000 | 4,000 | 4,000 (`0xDEADBEEF`) |
| `lit-copy-kernel-wait-parity-1` (GPU 3) | 2,000 | 4,000 | 4,000 (`0xDEADBEEF`) |
| `lit-copy-kernel-no-barrier-after-init` (GPU 3) | 2,000 | 4,000 | 0 |

**SASS** (`sass-excerpts.txt`). Thread 0: `SYNCS.ARRIVE.TRANS64` with the 16 transaction bytes, then `UBLKCP.S.G` in an `ELECT` loop; every thread: the `SYNCS.PHASECHK.TRANS64.TRYWAIT` loop, `LDS`, `STG`; no fence. `try_wait.parity.relaxed.cta` compiles to the same `TRYWAIT` as the default (acquire) one: the relaxed-wait twin is the right copy's instructions under every ptxas.

**What it shows and what it cannot.** No thread of the proved text loaded anything but its launch's source word (HW0; the harness's positive controls fired on the same GPU the same hour, in other runs, none of them a copy): the completion the wait observes has the copy's bytes in shared memory for the generic `LDS`, as the text's implicit proxy fence after completion says. The relaxed-wait twin is hidden by ptxas. `no-wait` and `wait-parity-1` read the poison in every word (HW+): without a wait, or with one at parity 1 that a fresh barrier passes at once, the loads run before the copy lands; neither faulted, though each CTA may exit with its copy pending. `no-barrier-after-init` never failed, hidden by ptxas: every build wraps thread 0's init (and its arrive and copy) in `BSSY.RECONVERGENT`/`BSYNC.RECONVERGENT`, so at block 2, one warp, thread 1 reaches its wait only after the init. Not run, as certain hangs beyond the two hanging copies the task allows (T1503's parity-flipped ring and T1501's `bar-skip`): `expect-tx-32`, `no-arrive`.

**Caveats.** One B300, shared and time-sliced. A stale `LDS` after a context switch reads 0 rather than the poison (T1501's probe); it would hide only where the source word is 0 (random 32-bit words).

**Files.** `ptx/`, `outputs/<set>/<ptxas>/<row>.txt`, `outputs/summary.txt`, `sass-excerpts.txt`, `sha256.txt`.
