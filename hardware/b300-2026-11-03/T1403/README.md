# T1403 (one-shot query before an empty commit, B300): withdrawn, superseded by T1416

**Withdrawn** (November 21, on the other side's review, coordination issue comment 7062310583). Both question rows, `query_commit` (mode 0: relaxed peek, then the commit) and `query_after_commit` (mode 13: peek, `tcgen05.fence::after_thread_sync`, commit), commit with no state space on the `.shared` offset `word`, which is undefined (S:45158–45160, S:5624–5627; see [T1402](../T1402/README.md)). The filed README cited "modes 1–2": the rows are modes 0 and 13, with mode 1 (`query_native`) the control; mode 2 is `commit_init` ([T1407](../T1407/README.md)). What a one-shot query sees of its own thread's later empty commit stays covered by earlier records whose commit names `.shared::cluster` (T429's calibration, [queries](../../index/queries.md)).

**What ran** (kept as evidence; machine, runs and trials as in T1402). The peek answered true (marker 1) in 6,144 of 6,144 trials in each of modes 0 and 13, and false in 6,144 of 6,144 in mode 1; every row drained and printed `row_exit=0`.

**SASS** (driver JIT, identical in both runs; quiet builds, flooded in parentheses). `query_commit`: `SYNCS.PHASECHK.TRANS64` at `0x1c0` (`0x330`), `UTCBAR [UR4], URZ` at `0x1d0` (`0x340`); `query_after_commit`: `0x1b0` and `0x1e0` (`0x320`, `0x350`); `query_native`: query at `0x190` (`0x300`), native arrive at `0x1a0` (`0x310`).

**Superseded by [T1416](../T1416/README.md).** Modes 0, 13 and 1 of the corrected `receipt-order` (commit naming `.shared::cluster`), rerun on November 21 under the driver JIT 13.4, quiet and flooded: the peek answered true in 3,072 of 3,072 trials in each of modes 0 and 13, and false in 3,072 of 3,072 in mode 1, with no wait on the peek before the commit or arrive in any build's SASS.

**Files.** As in T1402: `run/`, `sass/` (these three rows), `sha256.txt`.
