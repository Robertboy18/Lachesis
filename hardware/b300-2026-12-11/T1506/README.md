# T1506 (B300): whole warps of one CTA at two lines of one aligned CTA barrier complete it every time, and each reads what the other stored before it: HW0 cal.; lanes of one warp at two lines hang: HW+

**Question.** PTX says of `.aligned`: "it indicates that all threads in CTA will execute the same barrier{.cta} instruction" and, of conditionally executed code, that otherwise "behavior is undefined" ([S:26734–26737](../../../reference/ptx-isa-9.4.txt#L26734)), while "Different warps may execute different forms of the barrier{.cta} instruction using the same barrier name and thread count" ([S:26739–26746](../../../reference/ptx-isa-9.4.txt#L26739)); `bar.sync` is `barrier.sync.aligned` ([S:26755–26757](../../../reference/ptx-isa-9.4.txt#L26755)). The model reads "the same instruction" within each warp and calls fine two warps that reach `bar.sync 0` from two lines; read CTA-wide, PTX calls them undefined. The litmus tests `collectives/aligned-bar-sync-two-warps-two-sites-undefined` and `collectives/cta-branched-aligned-bar-sync-two-sites` have the shape. The records had only lanes of one warp at two lines, which hang or fault ([collectives-aligned.md](../../index/collectives-aligned.md), line 5). Does the barrier complete every time when whole warps take different lines? Does a store before one warp's line reach a load after the other warp's line, in both directions, in global and shared memory?

**Program** (`hardware/tests/bar-two-sites/test.cu`, `body.inc`, `run.sh`, `audit.py`). W warps per CTA (2, 4 or 8), all lanes live, 2,048 rounds per launch. 64-thread CTAs run 16 per SM (2,368 CTAs), 256-thread CTAs 4 per SM (592). In round k, one warp chosen by a hash of (k, CTA, launch) first spins 0–1,023 cycles, so which line is reached first changes from round to round. Then every thread:
- stores k to its word of buffer k & 1 (global: the CTA's own lines; shared: its array);
- reaches its warp's line: warp w takes line (w + k) & 1, so half the warps are at each line and every warp takes both over the rounds; in `_one` rows warp k mod W is alone at line B;
- passes the barrier and loads the word of another lane of warp rw (rw = w + 1 + lane mod W; in `_w2` rows half the lanes read the other warp, half another lane of their own), which must be k.

A buffer is rewritten two rounds later, after every reader of it has reached the next round's barrier. Each line has its own code before and after it, so ptxas cannot merge the two lines without changing that code. The shapes, all in inline PTX (`body.inc`):
- `onesite`: one `bar.sync 0` line for all warps, the defined baseline;
- `diamond`: `@p bra`, a `bar.sync 0` in each arm (the branched litmus shape);
- `far`: the same, with 64 dependent `mad` after line A's load and 64 before line B's barrier in the PTX (ptxas sinks line B's chain below its barrier, leaving the two barriers about 71 SASS instructions apart);
- `call`: line B in a `__noinline__` function (`CALL.REL.NOINC` in SASS);
- `guarded`: `@p bar.sync 0; @!p bar.sync 0;` then common code (the guarded litmus shape); `guardedx`: the same with different guarded code after each line;
- `spell`: `bar.sync 0` against `barrier.cta.sync.aligned 0`; `spellna`: against the non-aligned `barrier.sync 0`;
- `arrive`: producers store and `bar.arrive 0, N`, then `bar.sync 1, N`; consumers `bar.sync 0, N`, load, then `bar.arrive 1, N` (PTX's producer and consumer example). Roles change between rounds, so odd rounds use barriers 2 and 3 and no warp's `bar.arrive` is followed by another instruction on the same barrier before its round completes (S:26746–26749);
- `counted`: warps 0–1 at `bar.sync 1, 64` on two lines, the other warps at `bar.sync 2, N − 64` on two other lines, each warp reading within its group;
- `popc`: `bar.red.popc.u32` on two lines; every thread's result must equal the CTA's count of true predicates, computed by the host per round.

Calibrations, in the same process:
- `cal_nobar`: the diamond with no barrier: loads must be stale;
- `cal_late`: line B's warps store after their barrier: loads of their words must often be stale. This is the window a store not yet performed at the barrier would open;
- `cal_popcneg`: line B reduces `!q`, so its count is wrong unless half of line B's predicates are true;
- `hang_watchdog_w2_s`: warp 1 spins forever while warp 0 waits at `bar.sync 0`: a sure hang;
- `hang_lanes_{far,diamond,guarded}_w2_s`: lanes 0–15 and 16–31 of warp 0 at the two lines.

Each launch has a 20 s host watchdog (10 s for `hang_` rows), which prints `HANG` and exits; each `hang_` row is one launch of one CTA, followed by a vector-add sanity run.

**Builds.** ptxas 12.9 (V12.9.86), 13.0, 13.1, 13.2 and 13.3 for `sm_103a`, and nvcc 13.3's compute_103a PTX for the driver's JIT (`outputs/build.txt`). ptxas 13.3 and 12.9 for `sm_100a` and `sm_90a` were built as a check (`outputs/audit-sm100a-sm90a.txt`).

**SASS** (`audit.py`; `outputs/audit.txt`, `sass-excerpts.txt`). In every build, every kernel keeps one barrier instruction per PTX line: two for each two-line shape, eight for `arrive` (two per barrier, four barriers), four for `counted`. That holds for all five `sm_103a` builds, the JIT's and the four `sm_100a`/`sm_90a` checks. (`audit.txt` prints `MERGED` for the JIT's four `call` kernels: there line B is in a function of its own, `siteB`, reached by `CALL.ABS.NOINC`, which the script does not count; its `BAR.SYNC` is there.) The forms:
- the diamonds, `guarded`, `guardedx`, `spell`, `popc` and `counted` compile to predicated pairs, `@!P0 WARPSYNC.ALL; @!P0 BAR.SYNC.DEFER_BLOCKING 0x0` then `@P0 WARPSYNC.ALL; @P0 BAR.SYNC.DEFER_BLOCKING 0x0`, so a warp executes both, one predicated off. ptxas if-converts the branched diamond, so as compiled the branched litmus shape and the guarded one are the same program;
- `far`, `call` and `spellna` (global) keep a branch, an unpredicated `WARPSYNC.ALL; BAR.SYNC` in each arm. `call` reaches line B through `CALL.REL.NOINC`, and `far`'s two barriers sit about 71 instructions apart;
- `arrive` keeps `BAR.ARV 0x0, 0x40` and `BAR.SYNC 0x0, 0x40` on different lines, and so on per barrier.

So in every row, the two warps' barriers are two machine instructions at two addresses, and the compiler orders nothing the question asks. The machine decides every row.

**Runs.** December 11, 01:36–01:38 EST, GPU 6 (driver 620.70.10), backfill beside another user's process. Each of the six builds ran every question and `cal_` row, 16 launches of 2,048 rounds (`outputs/run-<build>.txt`); then 13.3 ran the `hang_` rows, one launch each (`outputs/hang-13.3.txt`).

**Result.** Every round of every row completed, in every build. Counts are per build; an expected zero is zero in all six.

| Rows | Reads per row | Stale | Wrong `popc` counts |
|---|---|---|---|
| `onesite`, the baseline (4 rows) | 4,966,055,936 | 0 | |
| `diamond`, `far`, `call`, `guarded`, `guardedx`, `spell`, `spellna` (32 rows) | 4,966,055,936, of them 2,483,027,968 of a word stored before the other line (1,086,324,736 in `_one` rows) | 0 | |
| `arrive` (4 rows; `_one`, 2 rows) | 2,483,027,968; 4,345,298,944, all across the two lines | 0 | |
| `counted` (4 rows) | 4,966,055,936 | 0 | |
| `popc` (6 rows) | 4,966,055,936 | 0 | 0 of 4,966,055,936 |
| `cal_nobar` (6 rows) | 4,966,055,936 | 2.39–4.17 billion | |
| `cal_late`, global (2 rows) | 4,966,055,936 | 0.93–1.17 billion | |
| `cal_late`, shared (2 rows) | 4,966,055,936 | 67–377 million | |
| `cal_popcneg` (4 rows) | 4,966,055,936 | 0 | 4.25–4.64 billion |

Over the 48 question rows and six builds that is 1,363,182,354,432 reads, 0 stale. `hang_watchdog_w2_s` hung, as it must. `hang_lanes_far`, `hang_lanes_diamond` and `hang_lanes_guarded` hung too, each in its one launch of one CTA: 16 lanes of warp 0 at one line and 16 at the other never complete the barrier, whether the lines are branch arms (`far`) or a predicated pair (`diamond`, `guarded`). The sanity run passed after each.

**What it shows and what it cannot.** On the B300 whole warps that reach one aligned CTA barrier from two lines meet there as they do at one line: the barrier completes, orders each warp's stores before it with the others' loads after it, in global and shared memory: in both directions where both lines are `bar.sync` (or a spelling of it) or `bar.red`, and from the `bar.arrive` line to the `bar.sync` line in `arrive`, whose return leg completes but has no load to check, and counts right in `bar.red.popc` (HW0; the calibrations fired in the same process). So the machine does what the model's reading says, where "the same instruction" is asked within each warp, and shows none of the undefined behavior the CTA-wide reading of S:26734–26737 allows. Lanes of one warp at two lines hang (HW+, one launch each), as earlier records found for `bar.sync` ([collectives-aligned.md](../../index/collectives-aligned.md), line 5), and if-converted lines do not save them.

**Caveats.** One B300, one driver, time-sliced with another user's context; an H200 has not run it (`hardware/tests/h200-owed/run.sh`). A compiler that duplicates or merges an aligned line could still break such a program; none of the builds tried did.

**Files.**
- `outputs/build.txt`: the nvcc lines and versions;
- `outputs/audit.txt`: `sm_103a`, five builds and the JIT's;
- `outputs/run-<build>.txt`, `outputs/hang-13.3.txt`: every row as printed;
- `outputs/audit-sm100a-sm90a.txt`;
- `sass-excerpts.txt` and `sha256.txt`.

Raw outputs (binaries and full SASS) are in `<hw-outputs>/t1506/` on our B300 node (`SHA256SUMS`).
