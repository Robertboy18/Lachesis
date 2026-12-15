# T1473 (B300): a two-stage FULL/EMPTY mbarrier pipeline in a runtime-bounded loop, its wait parity flipping at each wrap, never let a consumer read a stage's previous use: HW0 cal.; nor its next use, which the refill's round trip alone may explain: HW0 cal., delay?

**Question.** PTX: the `.parity` waits "test for the completion of the phase indicated by the integer parity of the operand phaseParity, which denotes either the current phase or the immediately preceding phase of the mbarrier object" ([S:29899–29906](../../../reference/ptx-isa-9.4.txt#L29899)). An arrive without `.sem` is `.release` and a wait without `.sem` is `.acquire`, both at `.cta` ([S:29489–29499](../../../reference/ptx-isa-9.4.txt#L29489), [S:29944–29951](../../../reference/ptx-isa-9.4.txt#L29944)), and a release pattern synchronizes with an acquire pattern observing it ([S:7278–7280](../../../reference/ptx-isa-9.4.txt#L7278)).

The shape is the TMA and tcgen05 kernels' K loop:
- K:c70-blackwell-gemm:715–791, the producer. `nounroll` at :716; the EMPTY wait by parity `%r2536` at :727; `mbarrier.arrive.expect_tx` on FULL at :739; `elect.sync` at :765; the stage's tensor copies completing on FULL at :780 and :784; the back edge on the runtime count `%r46` at :791.
- K:c70-blackwell-gemm:1455–1646, the consumer. The FULL wait by parity `%r2571` at :1466; `tcgen05.commit` arriving on EMPTY at :1638.
- K:triton-descriptor-sm100:946–966: in one loop, the stage index wraps at 2 (:947) and the parity flips (:950) before the parity wait (:959); the back edge is on the runtime count `%r5` (:966).

Every iteration runs the same barrier operations on the same words, so each stage's barriers advance one phase per use, and the parity a wait names must flip at each wrap. Reset's front end does not refuse mbarrier waits in a loop as it does barriers, but no record had the multi-iteration ring. Does the B300 ever show a consumer, after its parity wait on FULL, reading the stage's previous use (stale) or its next use (newer)?

**Program** (`hardware/tests/mbar-pipe/probe.ptx.in`, `run.sh`). 64 threads per CTA, 296 CTAs, 64 launches per row.
- **Source table.** Before the loop every thread writes part of this launch's table: 16 bytes per iteration, every word v_k = epoch × 2,048 + k + 1. The writers fence it with `fence.proxy.async.global` and meet `bar.sync 0`. Then lane 0 of warp 0 produces, lane 0 of warp 1 consumes, and the other lanes exit.
- **Barriers.** FULL[s] and EMPTY[s], count 1, s ∈ {0, 1}, initialized by thread 0 before `fence.mbarrier_init.release.cluster`, `fence.proxy.async.shared::cta` and the CTA barrier; the first word of each stage's 16-byte DATA[s], the word the consumer loads, is zeroed at launch.
- **The loop.** Its trip count, 2,048, is read from a global word (`ld.volatile`) and it is marked `nounroll`. Iteration k uses stage s = k & 1 in phase ph = (k >> 1) & 1.
- **Producer.** It waits on EMPTY[s] with parity ph ^ 1 (a fresh barrier's parity-1 wait passes, T1411), fills DATA[s] with v_k, and signals FULL[s].
- **Consumer.** It waits on FULL[s] with parity ph (`try_wait.parity` retry loops), loads DATA[s]'s first word (`ld.shared.u32`), counts the value stale (below v_k: the stage's previous use, k − 2, or the launch's 0), fresh or newer (above v_k: its next use, k + 2), and arrives on EMPTY[s].

Arms:
- `st`: `st.shared` of v_k, then `mbarrier.arrive.release.cta` on FULL[s].
- `bulk`: `mbarrier.arrive.expect_tx.release.cta` of 16 bytes on FULL[s], then `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes` of the table's entry into DATA[s], completing on FULL[s]. Its consumer runs `fence.proxy.async.shared::cta` between its generic load and its EMPTY arrive, as PTX requires before an async-proxy refill of bytes a generic access read ([S:7051–7053](../../../reference/ptx-isa-9.4.txt#L7051), [S:20837–20839](../../../reference/ptx-isa-9.4.txt#L20837)).

Rows (`<arm>_<row>`):
- `q`: the question.
- `q_pd2000`: q with the producer spinning 2,000 cycles after each EMPTY wait, before the fill, so the consumer waits at FULL.
- `st_qr_d2000`, `bulk_qr_d2000`: q with the consumer spinning 2,000 cycles after its FULL wait, before its load: the `war_d2000` rows' twin with the EMPTY block in place. The spin comes before the load, so it does not widen the gap between the load and the EMPTY arrive after it.

Calibrations, each keeping exactly one arrival per phase (no phase races unobserved):
- `st_late_d0`, `st_late_d2000`: the FULL arrive before the store, the store behind 0 or 2,000 cycles.
- `bulk_split`: the copy completes on a separate SINK[s] barrier (the producer waits on it before reusing the stage and before exit), while FULL[s] gets a plain release arrive.
- `*_early_pd2000`: the consumer's load moved above its FULL wait, with the producer lagging 2,000 cycles.
- `st_war_d0`, `st_war_d2000`, `bulk_war_d2000`: the consumer's EMPTY arrive, with its proxy fence in `bulk`, moved before its spin of 0 or 2,000 cycles and its load (newer values); the PTX of `*_war_d2000` differs from `*_qr_d2000`'s only in where that block sits and in the spin's label.

Each row ran 296 CTAs × 64 launches × 2,048 iterations = 38,797,312 iterations under ptxas 13.3 (V13.3.73), ptxas 12.9 (V12.9.86) and the driver JIT (driver 620.70.10), for `sm_103a`.

**Result.** Stale and newer loads per row, of 38,797,312 iterations each (`outputs/run-*.txt`):

| row | ptxas 13.3 | ptxas 12.9 | driver JIT |
|---|---|---|---|
| `st_q` | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 |
| `st_q_pd2000` | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 |
| `st_late_d0` | 33,207,934 stale / 0 newer of 38,797,312 | 32,260,920 stale / 0 newer of 38,797,312 | 38,667,759 stale / 0 newer of 38,797,312 |
| `st_late_d2000` | 38,797,157 stale / 0 newer of 38,797,312 | 38,797,174 stale / 0 newer of 38,797,312 | 38,797,028 stale / 0 newer of 38,797,312 |
| `st_war_d0` | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 |
| `st_war_d2000` | 0 stale / 38,759,105 newer of 38,797,312 | 0 stale / 38,759,121 newer of 38,797,312 | 0 stale / 38,759,052 newer of 38,797,312 |
| `st_qr_d2000` | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 |
| `st_early_pd2000` | 38,797,312 stale / 0 newer of 38,797,312 | 38,797,311 stale / 0 newer of 38,797,312 | 38,797,312 stale / 0 newer of 38,797,312 |
| `bulk_q` | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 |
| `bulk_q_pd2000` | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 |
| `bulk_split` | 38,797,312 stale / 0 newer of 38,797,312 | 38,797,312 stale / 0 newer of 38,797,312 | 38,797,312 stale / 0 newer of 38,797,312 |
| `bulk_war_d2000` | 0 stale / 38,758,595 newer of 38,797,312 | 0 stale / 38,758,594 newer of 38,797,312 | 0 stale / 38,758,355 newer of 38,797,312 |
| `bulk_qr_d2000` | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 | 0 stale / 0 newer of 38,797,312 |
| `bulk_early_pd2000` | 38,797,262 stale / 0 newer of 38,797,312 | 38,797,275 stale / 0 newer of 38,797,312 | 38,797,277 stale / 0 newer of 38,797,312 |

Every row exited 0, and every CTA's counts summed to its 2,048 iterations. In each toolchain no question row of either arm (`q`, `q_pd2000`, `qr_d2000`) read a stale or newer value, while in the same run:
- **The FULL arrive moved before the store.** The store was missed in 83.2–99.7% of iterations with no spin, and in all but at most 284 behind 2,000 cycles.
- **The bulk copy tracked by another barrier.** The consumer missed the copy in every iteration.
- **The load moved above the FULL wait.** It read stale in every iteration but at most 50.
- **The EMPTY arrive moved before the consumer's 2,000-cycle spin and load.** It gave the next use's value in all but 38,191–38,957 iterations (37,888 of them each launch's last use of a stage, which has no next use), where the same spin with the arrive in place (`qr_d2000`) gave none; with no spin (`st_war_d0`) none.

Two earlier runs agreed with this one in every row they shared, zero in every question row and every calibration firing at a similar rate: 04:14–04:21 without the `qr_d2000` rows, and 04:49–04:54 with a `bulk_war_d2000` lacking the proxy fence.

**SASS** (`sass-excerpts.txt`, every row and toolchain, `NOP`s included). In every toolchain each loop keeps its order with one `SYNCS` site per operation:
- **`st_q` producer.** `SYNCS.PHASECHK.TRANS64.TRYWAIT` on EMPTY, then `STS`, then `SYNCS.ARRIVE.TRANS64.A1T0` on FULL. 13.3 at 0xc50–0xcb0; 12.9 at 0xc10–0xc70; the JIT at 0xd30–0xd90.
- **`st_q` consumer.** `TRYWAIT` on FULL, then `LDS`, then the EMPTY `SYNCS.ARRIVE` (13.3 at 0xd80, 0xdb0, 0xe00), with no fence between, and the arrive issues before the `ISETP` consuming the load (0xe10 in the raw SASS): the write-after-read order is the mbarrier's, a hardware question.
- **`st_qr_d2000` consumer.** `TRYWAIT` on FULL, the `CS2R` spin, `LDS`, the EMPTY arrive (13.3: 0xd80, 0xdc0, 0xe30, 0xe70; 12.9: 0xd50, 0xd80, 0xdf0, 0xe30; the JIT: 0xe60, 0xea0, 0xf10, 0xf50). `st_war_d2000` has the arrive before the spin; `bulk_war_d2000` has `MEMBAR.ALL.CTA`, `FENCE.VIEW.ASYNC.S` and the arrive before it (13.3: 0xe50, 0xe60, 0xe90, the spin from 0xea0, `LDS` 0xf10).
- **`bulk_q`.** The producer's `SYNCS.ARRIVE.TRANS64` (`expect_tx`) comes before `UBLKCP.S.G`, which ptxas wraps in an `ELECT`/`BRA.U.ANY` loop over active lanes. The consumer's `LDS` is followed by `MEMBAR.ALL.CTA` and `FENCE.VIEW.ASYNC.S` before its EMPTY arrive (13.3 0xe60–0xed0; `bulk_qr_d2000` 0xee0–0xf40 after the spin). The write-after-read order there comes from the proxy fence's lowering, the fence PTX requires, not from the mbarrier alone.
- **Other calibration rows.** The moved instruction is where the row puts it: `st_late` has the arrive, the `CS2R` spin, then `STS`; `bulk_split` has the SINK `expect_tx`, `UBLKCP`, then the plain FULL arrive; `*_early` has `LDS` before the FULL `TRYWAIT`.
- **No other fence.** The `st` rows have no `MEMBAR` or fence in either loop; their one `MEMBAR.ALL.CTA` and the `FENCE.VIEW.ASYNC` lines are the setup's, before the loops.

**Caveats.**
- Producer and consumer share one SM; shared memory only.
- One lane each produces and consumes, where the kernels elect one lane of a warp (T1474's `arr` rows have whole warps).
- A plain store and a 16-byte non-tensor bulk copy stand for the kernels' `cp.async.bulk.tensor`. A generic `ld.shared` stands for `tcgen05.mma`'s operand reads, and a release arrive for `tcgen05.commit` (T1463 and the tcgen05 topic files cover commits).
- Two stages, where c70 rings deeper.
- B300 only, GPU 4, shared with another member's backfill job (98–100% utilization in 183 of 190 one-second samples, `outputs/util.txt`). Run through the agent board as a backfill, 2026-12-09 05:07–05:12 EST; driver 620.70.10. A smoke pass (2 launches × 256 iterations, ptxas 13.3) preceded it and agreed.
- The write-after-read direction is HW0 cal., delay?. `war_d2000` fired because its load ran 2,000 cycles after its EMPTY arrive. In every question row, `qr_d2000` included, the load issues before the arrive, and even with the arrive about ten instructions before the load and no spin (`st_war_d0`: 13.3 arrive 0xda0, `LDS` 0xe40) no refill landed first. So the refill's round trip (the arrive, the producer's next `TRYWAIT` observing the phase, its fill) alone may explain the zero newer. Testing the hold itself would need the load to complete well after the arrive issues, which this shared load does not do.

**Meaning.** In a two-stage ring run by one loop, each parity wait waited for the phase it names:
- the producer's release arrive (or the bulk copy's `complete_tx`) published each use of a stage to the consumer's acquiring wait;
- no stage's next fill reached the consumer's load before it, the consumer's EMPTY arrive (behind its proxy fence, in the bulk arm) coming after that load, though the refill's round trip alone may explain this.

The stale outcome did not occur while its matched calibrations fired in the same run: HW0 cal., B only, one machine and three compilers. The newer outcome did not occur either, while moving the EMPTY block before a 2,000-cycle delay produced it, but delay alone may explain its absence: HW0 cal., delay?. These are PTX's orders, so the record supports `forbidden` for `mbarrier/ring-one-stage-loop-parity-flips-each-wrap-load-not-previous-use` and its two-iteration copy `mbarrier/ring-one-stage-two-iterations-unrolled-second-load-not-first-use`, whose outcomes are stale reads; their `program clean` also rests on the EMPTY arrive ordering the load before the refill, PTX's order (S:29489–29491, S:7278–7280), which this record does not separate from delay. It supports `bad` for their twins with the FULL arrive before the store (`st_late_*` fired). The litmus files ring one stage (the parity flipping every iteration); the record rings two.

**Files.**
- `outputs/run-13.3.txt`, `outputs/run-12.9.txt`, `outputs/run-jit.txt`: each row's result lines `[stale, fresh, newer, arm]` per CTA per launch, with counts.
- `outputs/gpu.txt`, `outputs/util.txt`, `outputs/status.txt`: as in T1472.
- `sass-excerpts.txt`: every row, every toolchain.
- `sha256.txt`.

Raw outputs (every row's PTX, cubin, SASS and output, the smoke pass, and the earlier runs in `run1/` and `run3/`) are in `<hw-outputs>/t1473/` on our B300 node (`SHA256SUMS`). Rerun: `SASS_DIR=<dir> CUDA_HOME=/usr/local/cuda-13.3 PTXAS=/usr/local/cuda-13.3/bin/ptxas hardware/tests/mbar-pipe/run.sh` (drop `PTXAS` for the driver JIT; `ROWS` selects rows by their `arm:row:arm:mode:D:PD` specs).
