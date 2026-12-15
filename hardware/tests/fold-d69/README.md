# fold-d69 (HWFOLD1): does an observed completion make a bulk operation's accesses visible to the generic proxy at its observer?

**Question.** Folding D69 into `Graph.exits` (`docs/model/DESIGN.md`, D69; `docs/model/design/Consistency.md`, C12) makes the observed completion of a bulk operation an exit of the operation's accesses into the generic proxy at the observing thread, so ordinary causality and a `fence.proxy.async` after it order them against later async-proxy accesses. C12's stricter form counts no such exit and calls both patterns below races; the fold certifies them.

- **A, cross-CTA.** CTA W's bulk write to global memory (`cp.async.bulk.global.shared::cta.bulk_group`, or `cp.reduce.async.bulk ... .add.u32`) completes, its bulk group waited for (`cp.async.bulk.wait_group 0`); W release-stores a flag (`st.release.gpu`); CTA R, on another SM, acquires it (`ld.acquire.gpu`), runs `fence.proxy.async.global` and reads the bytes through the async proxy (`cp.async.bulk.shared::cta.global`). PTX: the completion "is followed by an implicit generic-async proxy fence" whose result is visible "as soon as its completion is observed" (S:20841–20843), composed with other synchronization by S:27092–27096. Can R's copy return the old bytes?
- **B, the tensor-map corner.** A tensor load (`cp.async.bulk.tensor.1d`) reads its map through the tensormap proxy; its completion is observed (the mbarrier wait); a `fence.proxy.async.global` follows; then an async overwrite of the map's bytes (`cp.async.bulk.global.shared::cta`). PTX lists the map read in the operation whose completion is awaited (S:23083–23093) but gives no crossing out of the tensormap proxy (S:27013); the fold rests on D69 counting the map read. Can the overwrite reach the earlier map read?

Each question row has a calibration the hardware can visibly get wrong, so that a zero means something.

## The probe

256-thread CTAs, one per SM (dynamic shared memory over half the SM; the harness refuses any other residency), every SM used. Warps 1–7 of W's CTA (A) or of every CTA (B) stream 16-byte stores to their own 64 KiB while the leader runs (`FLOOD=1`), so the memory system is busy.

**A.** Roles from `%smid`: SM s < S/2 is W of pair s, SM s + S/2 is R (74 pairs on a 148-SM B300, likely across the two dies); a CTA whose `%smid` changed during the launch voids its pair's trials. Each trial owns a fresh 512-byte line (`LINE`), `0xa5a5a5a5` (OLD) in every word at launch. R reads the line through a bulk copy (the prime: it must read OLD, else the trial is void, `prime_not_old`), then stores `go`; W, polling `go`, issues a 96 KiB bulk store of its shared memory to its own scratch (`QUEUE`), then the line's write (`a_*`: a bulk copy of `0x5a5a5a5a`, NEW; `*_red`: a bulk `.add.u32` of NEW − OLD), one bulk group, then the row's wait and flag; R polls the flag (bounded at 2^25 cycles; a timeout is counted), runs the row's fence and copies the line into shared memory again, waits, and counts OLD words and words neither OLD nor NEW. The queue holds the line's write in W's bulk pipeline for about its drain time, so without the wait the flag leaves well before the line lands. 4,096 trials per pair per launch, launched repeatedly for 60 s per row.

**B.** Each trial owns a fresh 128-byte map slot in global memory, which the host fills before each launch with old map `PAR` (launches alternate `PAR`), and a 128-byte shared copy of new map `PAR`. The two maps are one-dimensional `uint32` tiled maps of one 32-word box over four tiles 512 bytes apart (`0xa0a0a0a0` old 0, `0xb0b0b0b0` new 0, `0xa1a1a1a1` old 1, `0xb1b1b1b1` new 1), so old and new map `PAR` differ in one address bit; the harness checks the encoded bytes (`map_diff`) and refuses maps differing beyond one 4-byte word, so no torn read can mix them into an invalid map. Per trial the leader acquires the slot (`fence.proxy.tensormap::generic.acquire.gpu`, the host wrote it; it invalidates the descriptor cache line), runs the row's sequence of load and overwrite, waits for both, and classifies the loaded box: all old (`old`), all new (`new`), all the previous launch's new tile (`prev`: a map surviving the acquire across launches) or anything else (`mixed`). 4,096 trials per CTA per launch, 148 CTAs, 60 s per row.

## Rows, predictions and what they separate

Predicted before the run; counts are per toolchain (13.3 and 12.9 separately), each row of the order of 10^8 valid trials. In A, `stale` counts valid trials with at least one OLD word in R's read; in B, `new` counts trials that loaded the new map's tile.

| row | sequence | model | predicted count |
| --- | --- | --- | --- |
| `a_main` | queue, bulk write, `wait_group 0`, `st.release.gpu` flag; `ld.acquire.gpu`, `fence.proxy.async.global`, bulk read | fold: ordered; C12's stricter form: race | `stale=0` |
| `a_red` | `a_main` with the write a `cp.reduce.async.bulk .add.u32` | as `a_main` | `stale=0` |
| `a_nowait` | `a_main` with the wait after the flag store (the completion not observed when the flag is released) | race under every reading | `stale>0`, at a rate below `a_cal`'s but within 100× of it |
| `a_bare` | `a_main` with relaxed flag and poll and no reader fence (the wait kept) | race under every reading | `stale=0` |
| `a_cal` | wait after the flag, relaxed flag and poll, no fence: nothing orders the read | race | `stale>0`, between 10^-3 and 0.5 of valid trials |
| `a_cal_red` | `a_cal` with the reduce | race | `stale>0`, within 10× of `a_cal`'s rate |
| `b_main` | acquire, load, mbarrier wait, `fence.proxy.async.global`, overwrite | fold: ordered; C12's stricter form: race | `new=0` |
| `b_race` | acquire, load, overwrite at once, then the wait (the overwrite issued before the completion is observed) | race | `new=0` or rare (below 10^-6) |
| `b_pre` | acquire, overwrite, load at once (no wait or fence between) | race | `new>0` in at least half the trials, `old` the rest |
| `b_detect` | acquire, overwrite, `wait_group 0`, `fence.proxy.async.global`, `fence.proxy.tensormap::generic.release.gpu`, acquire, load | ordered (refused by name in the model, Faults §5; here only the detector) | `new` in every trial, `old=0` |

Every row: `other_words=0` (A), `mixed=0` and `prev=0` (B), `prime_not_old=0`, `flag_timeouts=0`, `missing=0` and `aborted=0` (a missing record only beside a timeout or abort), `moved_trials` near 0, `row_exit=0`. A row with `other_words`, `mixed` or `prev` above 0 is reported and not read further. The harness prints its running totals every 10 s (`progress`), so a row killed by its timeout or a launch error still reports what it counted.

**Calibrated zero.** A question row reading 0 is calibrated when its calibration fired at rate p (fired trials over valid) and (1 − p)^n < 0.01, n the question row's valid trials, both from the same toolchain: had the question row been as unordered as its calibration, a zero would have had probability below 1%. `a_main` and `a_bare` are calibrated by `a_cal`, `a_red` by `a_cal_red`, `b_main` by `b_race`. What a firing calibration shows is narrower than it sounds: `a_cal` fires in the window before the completion (the flag leaves before the wait), so it shows that this geometry exposes an unordered bulk write to R's copy, not that a visibility lag after the completion would have shown. Such a lag would have to outlast R's cross-SM flag latency (the `r_lag` bins) to be seen by any row. The decisive A pair is `a_nowait` firing against `a_main` at 0 (the same instructions, the wait moved before the flag), read with `a_bare`.

What each outcome separates:

- **`a_main` or `a_red` stale ≥ 1** (SASS PASS, `other_words=0`): the machine returned an old byte in a pattern the fold certifies: the fold is unsound for A here, and C12's stricter form must stay. One valid stale trial suffices; report its `w_cycles`, `r_lag` and SMs.
- **`a_main` and `a_red` 0, calibrated:** no stale read where the unordered geometry produces them: the hardware does not contradict the fold for A, as compiled (the audited SASS).
- **`a_bare` 0** (predicted): the full wait alone closes the window, before any release, acquire or fence; so the run cannot show that the fold's acquire and fence are needed on this machine, only that the fold certifies nothing the machine breaks. **`a_bare` fires:** the completion alone does not place the writes where another SM's async read sees them, and the main rows' zero then rests on the release, acquire and fence: a sharper test of the fold's composition.
- **`a_nowait` fires** (predicted): a release does not make an unawaited bulk write visible, so the completion's observation is what orders the main rows, as D69 says. **`a_nowait` 0** with `a_cal` firing: the release's `MEMBAR` (named in the audit) drains the bulk writes as compiled, and the main rows' zero does not isolate the completion.
- **`a_cal` 0:** no window opened in this geometry; every A zero is uncalibrated (HW0 uncal.). Rerun with a larger `QUEUE` (up to 112 KiB) or `LINE`.
- **`b_main` new ≥ 1** (with `b_detect` clean, `mixed=prev=0`): an overwrite reached a map read whose completion had been observed: the fold is unsound for B.
- **`b_race` fires:** an overwrite issued before the completion is observed can reach the load's map read, so `b_main`'s zero is calibrated: the completion is what keeps the overwrite from the map read, as D69's counting of the map read says. **`b_race` 0** (predicted) with `b_detect` clean: the map is read before a later bulk write lands even without the wait, so `b_main`'s zero is uncalibrated, the hardware cannot separate counting the map read from not counting it, and the fold's B case rests on PTX's text (S:23083–23093) and on the data dependence (a completed load's tile was addressed through the map it read).
- **`b_pre`:** its `new` fraction shows how the bulk pipeline orders an earlier unawaited overwrite before a later map read; `old > 0` is the stale-map race the model's refusal of an async-written map covers ([Faults](../../../docs/model/design/Faults.md) §5), recorded, not this fold's question.
- **`b_detect` old > 0:** a fenced, acquired load does not read the slot's async-written map, so no B row detects anything; B is void.

## SASS check (`audit.py`)

go.sh assembles every row with each ptxas, keeps `fold-d69-<row>.{ptx,cubin,sass}`, and runs `audit.py` on the SASS (`cuobjdump -sass` of the very cubin the run loads) before any GPU work; any verdict but PASS stops the script. Each check is a statement about every path of the instruction-level control flow (a guarded instruction counts as passed and is marked in the listing):

- A: every path from the writer's bulk ops (`UBLKCP.G.S`, `UBLKRED.G.S`) to the flag store (`STG.E.STRONG.GPU`) passes `DEPBAR.LE SBn, 0x0` (`WAIT=1`; with `WAIT=0` some path avoids it and the wait follows the flag) and a `MEMBAR.(ALL|SC).(GPU|SYS)` (release rows, after the `DEPBAR` where both are present; relaxed rows: some path passes no `MEMBAR`); every path from R's flag poll (`LDG.E.STRONG.GPU`) to its copies (`UBLKCP.S.G`) passes `CCTL.IVALL` (acquire rows; relaxed rows: some path avoids it) and `FENCE.VIEW.ASYNC.G` (fenced rows, after the `CCTL.IVALL` where both are present; unfenced rows: some path passes neither that fence nor a `MEMBAR`, else the row would be compiler-ordered).
- B: every path to the load (`UTMALDG`) passes the slot's acquire (`UTMACCTL.IV`); `b_main`: every path load → overwrite (`UBLKCP.G.S`) passes `FENCE.VIEW.ASYNC.G`, and every path load → that fence passes the mbarrier wait (`SYNCS.PHASECHK`); `b_race`: some path load → overwrite passes no wait, fence or `MEMBAR`; `b_pre`: some path overwrite → load passes none of those nor `UTMACCTL`; `b_detect`: every path overwrite → load passes `DEPBAR.LE`, then `FENCE.VIEW.ASYNC.G`, then `UTMACCTL.IV`.
- UNDECIDED: an unexpected shape (A: other than two writer ops, two reader copies, a flag store and a poll; B: other than one `UTMALDG` and one `UBLKCP.G.S`; an indirect branch or call). The `.audit` file lists the checks and every wait, fence, `MEMBAR`, `CCTL` and copy with its address.

The opcode spellings are those of the B300 listings of T1437's run, T1419, T1434 and T1444 (a bulk reduce → `UBLKRED.G.S.ADD.F32.RN` in T1419, so the reduce rows match any `UBLKRED`; `ld.acquire.gpu` → `LDG.E.STRONG.GPU` then `CCTL.IVALL`; `st.release.gpu` → `MEMBAR.ALL.GPU` before `STG.E.STRONG.GPU`; `fence.proxy.async.global` → `FENCE.VIEW.ASYNC.G`; `wait_group` → `DEPBAR.LE SB0, 0x0`; the tensormap acquire → `UTMACCTL.IV`). A spelling ptxas changes shows as UNDECIDED or FAIL in the preflight, before any GPU time.

## Commands (from the checkout root, on a CUDA Linux host with one free B300)

```sh
export CUDA_VISIBLE_DEVICES=<one free B300>
# preflight, no GPU: every row under ptxas 13.3 and 12.9, PTX, cubin, SASS and check archived; exit 0 only if every check is PASS
ASSEMBLE_ONLY=1 OUT=/abs/new/dir/preflight hardware/tests/fold-d69/go.sh
# the run: the same preflight into a new directory, then 10 rows x 2 toolchains x 60 s, about 22 minutes
OUT=/abs/new/dir/run hardware/tests/fold-d69/go.sh > /abs/new/dir/run.log 2>&1
```

`CUDA_HOME` (default `/usr/local/cuda-13.3`) supplies `cuobjdump`, the headers and the driver stub; `PTXAS_LIST` (default `/usr/local/cuda-13.3/bin/ptxas /usr/local/cuda-12.9/bin/ptxas`) the assemblers; `CUDA_ARCH` defaults to `sm_103a`. `ROWS`, `SECONDS_PER_ROW`, `TRIALS`, `LINE`, `QUEUE` and `FLOOD` narrow or vary a run. The run ends with a summary line per toolchain and row; each row's full output is `OUT/<ptxas version>/fold-d69-<row>.out`. Judge each toolchain by its own calibrations and SASS; never pool toolchains.

**Not covered.** Same-SM pairs (T1437's same-SM calibrations never fired); a handoff within one cluster; the `.read` wait, through which D69 makes nothing visible and which ptxas compiles to the full wait's `DEPBAR` (T1444), so the machine cannot separate it; a tensor store, or a bulk-group completion, as B's tensor copy; the `try_cancel` response; the driver's JIT; the H200.
