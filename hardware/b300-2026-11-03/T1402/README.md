# T1402 (native arrive against an empty `tcgen05.commit`, B300): withdrawn, superseded by T1415

**Withdrawn** (November 21, on the other side's review, coordination issue comment 7062310583). Every question row is a program PTX leaves undefined, so no outcome of it changes a verdict ([writing-tests](../../index/writing-tests.md)):
- `COMMIT [word]` is `tcgen05.commit.cta_group::1.mbarrier::arrive::one.b64` with no state space, so its address is generic (S:45158–45160). But `word` comes from `mov.u32 word, mb`, which gives "an offset in the state space in which the variable is declared", here `.shared`, and a state space that does not match the address operand's is undefined (S:5624–5627). Modes 5, 17, 22 and 23 all commit this way.
- Modes 22 and 23 also make two arrivals on a count-one barrier with no true wait between them, so the second lands in phase 1 before any wait returned true for phase 0, against S:28897–28899.

As compiled, the commit reached the barrier: the driver JIT copies the address the `SYNCS` arrives use into `UTCBAR`'s operand (`phase_arrive_commit.flood0`: `UR6 = (CgaCtaId << 24) + 0x410` at `0x070`, the token arrive on `[UR6]` at `0x1a0`, `UMOV UR4, UR6` at `0x180`, `UTCBAR [UR4], URZ` at `0x1d0`), and every commit row completed its phase. That describes this binary, not a program PTX defines.

**What ran** (kept as evidence). B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4 (`driver=13040`). `receipt-order` in HWTEST1 and HWTEST2, quiet (`flood0`) and flooded (`flood1`), 1,536 trials (48 CTAs, 32 launches) per row, run and flood level; modes 22 and 23 ran only in HWTEST2. Every row drained (success 1) and printed `row_exit=0`.

| Row (mode) | Count | Result | Trials |
|---|---|---|---|
| `commit_arrive` (5) | 3 | `.noComplete` token's pending count 3 | 6,144 of 6,144 |
| `arrive_early` (6), `arrive_late` (14) | 3 | pending count 2, 3 | 6,144 of 6,144 each |
| `commit_plain_arrive` (17) | 3 | token high word `7ffff000` | 6,144 of 6,144 |
| `plain_early` (18), `plain_late` (19) | 3 | `7ffff000`, `7fffe800` | 6,144 of 6,144 each |
| `phase_arrive_commit` (22), `phase_commit_arrive` (23) | 1 | `fffff800` | 3,072 of 3,072 each |

**Superseded by [T1415](../T1415/README.md).** The corrected `hardware/tests/receipt-order/` names `.shared::cluster` on the commit (a `.shared::cta` address is also a `.shared::cluster` one, S:3285–3286) and replaces modes 22 and 23 by `pair_arrive_commit` and `pair_commit_arrive`, a token arrive and an empty commit on a count-two barrier, both arrivals in phase 0. Its rerun (November 21, driver JIT 13.4, quiet and flooded) gave `pair_arrive_commit` `7ffff800`, the commit's arrival applied before the earlier token arrive's, in 3,072 of 3,072 trials, with no wait between them in any build's SASS; modes 5, 6, 14 and 17–19 repeated the outcomes above.

**Files.** `run/`: both runs' raw outputs (`receipt-order-flood0.txt`, `receipt-order-flood1.txt`) and each run's `status.txt`. The driver JIT links each row inside the harness and prints its log only on failure, so these are also the build logs. `sass/`: each row's exact PTX (the preprocessed probe as run) and the driver JIT's SASS (`cuobjdump -sass`); HWTEST1's and HWTEST2's are byte-identical wherever both ran, so one copy is kept. `sha256.txt`: each file's hash and source. Cubins are not filed: the SASS carries every instruction word.
