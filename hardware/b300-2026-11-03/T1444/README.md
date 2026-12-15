# T1444 (xcta-proxy, B300): full-wait exit; entry calibration did not fire

**Result.** The unfenced exit calibration caught the overwrite in every trial (HW+); the other three exit rows were compiler-ordered by the overwriting thread's full bulk wait (CO). The unfenced entry calibration caught no stale words, so none of the entry rows can decide whether a bi-directional `fence.proxy.async.shared::cluster` in a peer CTA orders the actor's accesses (inc.). Neither direction bears on Lachesis's C12.

**Procedure.** One November 24, 2026 run, on an NVIDIA B300 SXM6 AC (148 SMs, driver API 13040), at `sm_103a`, assembled offline with ptxas `V13.3.73` and `V12.9.86`; both listings use `cuobjdump` `V13.3.73`. The handoff uses thread 0 in each CTA of a two-CTA cluster, with 200 KiB of dynamic shared memory per CTA, predicted residency one CTA per SM and `same_sm=0` in each row. The actor performs both tested accesses to its own shared bytes; the peer can supply a fence between waiting on the GO mbarrier and arriving on the BACK mbarrier. The actor copies 192 KiB from shared to global and overwrites shared tail first in exit, or writes NEW head last and then copies in entry. The entry rows keep a shared-store flood. Readback counts NEW words in the exit copy or OLD words in the entry copy as `fired_words`; `fired` counts trials with at least one such word. Other patterns would fail the row.

**Counts.** Each row, for each toolchain separately, checked 59,592,671,232 words in 1,212,416 trials, with `other=0`, `same_sm=0` and `row_exit=0`. Each build's 12 `sass_check` verdicts are PASS. The run ends with `DONE rc=0`. The links give the counts and audit headline in the [cleaned run log](xcta.out); the matching row files have the full arm, bucket and instruction listings.

| Row | 13.3.73 fired words / trials fired | 13.3.73 counts / audit | 12.9.86 fired words / trials fired | 12.9.86 counts / audit |
| --- | ---: | --- | ---: | --- |
| `cal_exit` | 1,435,503,780 / 1,212,416 | [10](xcta.out#L10) / [14](xcta.out#L14) PASS | 1,493,698,132 / 1,212,416 | [201](xcta.out#L201) / [205](xcta.out#L205) PASS |
| `q_exit` | 0 / 0 | [24](xcta.out#L24) / [29](xcta.out#L29) PASS | 0 / 0 | [215](xcta.out#L215) / [220](xcta.out#L220) PASS |
| `ctl_exit` | 0 / 0 | [39](xcta.out#L39) / [44](xcta.out#L44) PASS | 0 / 0 | [230](xcta.out#L230) / [235](xcta.out#L235) PASS |
| `bare_exit` | 0 / 0 | [54](xcta.out#L54) / [59](xcta.out#L59) PASS | 0 / 0 | [245](xcta.out#L245) / [249](xcta.out#L249) PASS |
| `cal_entry` | 0 / 0 | [69](xcta.out#L69) / [73](xcta.out#L73) PASS | 0 / 0 | [259](xcta.out#L259) / [263](xcta.out#L263) PASS |
| `q_entry` | 0 / 0 | [83](xcta.out#L83) / [88](xcta.out#L88) PASS | 0 / 0 | [273](xcta.out#L273) / [278](xcta.out#L278) PASS |
| `ctl_entry` | 0 / 0 | [98](xcta.out#L98) / [102](xcta.out#L102) PASS | 0 / 0 | [288](xcta.out#L288) / [292](xcta.out#L292) PASS |
| `bare_entry` | 0 / 0 | [112](xcta.out#L112) / [116](xcta.out#L116) PASS | 0 / 0 | [302](xcta.out#L302) / [306](xcta.out#L306) PASS |
| `match_entry` | 0 / 0 | [126](xcta.out#L126) / [135](xcta.out#L135) PASS | 0 / 0 | [316](xcta.out#L316) / [325](xcta.out#L325) PASS |
| `rq_entry` | 0 / 0 | [145](xcta.out#L145) / [154](xcta.out#L154) PASS | 0 / 0 | [335](xcta.out#L335) / [344](xcta.out#L344) PASS |
| `rctl_entry` | 0 / 0 | [164](xcta.out#L164) / [169](xcta.out#L169) PASS | 0 / 0 | [354](xcta.out#L354) / [359](xcta.out#L359) PASS |
| `rbare_entry` | 0 / 0 | [179](xcta.out#L179) / [188](xcta.out#L188) PASS | 0 / 0 | [369](xcta.out#L369) / [378](xcta.out#L378) PASS |

The matched rows each give 606,208 trials per arm, zero fired trials and words in either arm, and `short_pairs=0` (no measured delay arm shorter than its paired handoff). Median latencies below are measured clock cycles, not the elapsed store-to-copy issue interval. For each build the three `actor_code` checks print `same`: `q_exit`/`bare_exit`, `q_entry`/`bare_entry` and `rq_entry`/`rbare_entry` ([13.3](xcta.out#L189), [12.9](xcta.out#L379)). This compares the actor-window opcode sequences, not complete instructions or timing.

| Row | 13.3.73 hand / delay p50 | Arm lines | 12.9.86 hand / delay p50 | Arm lines |
| --- | ---: | --- | ---: | --- |
| `match_entry` | 930 / 992 | [127](xcta.out#L127) / [130](xcta.out#L130) | 927 / 992 | [317](xcta.out#L317) / [320](xcta.out#L320) |
| `rq_entry` | 510 / 552 | [146](xcta.out#L146) / [149](xcta.out#L149) | 505 / 552 | [336](xcta.out#L336) / [339](xcta.out#L339) |
| `rbare_entry` | 354 / 396 | [180](xcta.out#L180) / [183](xcta.out#L183) | 355 / 396 | [370](xcta.out#L370) / [373](xcta.out#L373) |

**Predictions and what the rows separate.** The pre-run plan (the test's row in `hardware/tests/common/README.md`, line 13, at `604c30078`, a commit of the job that wrote the test, not on main; its predictions are restated here) expected `cal_exit` to fire, the other exit rows and the release-handoff entry rows to read zero, and the entry calibration to fire in nearly every trial. The final prediction failed on both builds: zero without a handoff, explicit wait or fence does not show where the entry window closed, or even that the chosen entry geometry opened one.

| Row | Pre-run comparison | Reading on both builds |
| --- | --- | --- |
| `cal_exit` | Copy before the tail-first overwrite; with no wait or handoff, NEW must appear. | HW+: the copy can read the overwrite in this layout without the wait. This is not the witness-shaped row. |
| `q_exit` | Peer fence after the actor's `.read` wait and GO; predicted zero from the wait, independently of the fence. | CO: confirms the compiled shape, not a peer-fence effect. |
| `ctl_exit` | Actor fences instead; required zero. | CO: passes the numerical control but cannot isolate the actor fence either. |
| `bare_exit` | No fence with the same wait and handoff; predicted zero. | CO: the same full wait is present without a fence; zero says nothing about C12. |
| `cal_entry` | NEW head last, then copy, no handoff or fence; OLD must appear, expected on almost every trial. | inc.: no stale signature; the positive control failed even though the audited window contains no explicit synchronization instruction and the flood loop survives. |
| `q_entry` | Peer fence after release/acquire handoff; predicted zero because of the actor's release membars. | inc.: the release path already contains ordering instructions and the calibration failed. |
| `ctl_entry` | Actor's fence instead; required zero. | inc.: numerical control passed, but with no stale baseline it measures no fence effect. |
| `bare_entry` | Release/acquire handoff without a fence; predicted zero from release. | inc.: zero here cannot isolate the release or the peer fence. |
| `match_entry` | Peer-fenced release handoff versus its matched spin: firing `delay` with zero `hand` would separate the handoff path from elapsed time, not by itself the peer fence from release. | inc.: neither arm fires, so the comparison does not separate ordering from delay. |
| `rq_entry` | Relaxed handoff with peer fence versus its own matched spin. If both fire, the prediction was comparable rates; it allowed a null if the round trip outlasted the stale window. | inc.: neither arm fires; cannot tell whether a peer fence reaches the actor. |
| `rctl_entry` | Relaxed handoff with actor fence; required zero. | inc.: numerical control passed, but no positive counterpart fired. |
| `rbare_entry` | Relaxed handoff without a fence versus its own matched spin; delay must fire. Handoff as often as delay would leave a comparator for `rq_entry`; handoff zero against firing delay would implicate the round trip itself. | inc.: neither arm fires; the no-fence round trip is not a positive comparator. |

**Exit lowering.** On both builds the actor's `cp.async.bulk.wait_group.read 0` becomes `DEPBAR.LE SB0, 0x0`, the same wait as `cp.async.bulk.wait_group 0`. In `q_exit`, `ctl_exit` and `bare_exit` it waits for the copy before GO and before the actor can overwrite the shared source. The overwriting thread therefore cannot realize the witness's bad outcome on this hardware with either of these compiled shapes, whether or not it or the peer fences. See the actor windows in the [`q_exit` 13.3](13.3.73/xcta-proxy-q_exit.audit) and [`q_exit` 12.9](12.9.86/xcta-proxy-q_exit.audit) audits and the matching `.sass` listings; the late full wait is after the overwrite. This is not an HW0 result about a peer fence, or evidence for or against C12.

**Entry timing.** In `cal_entry` the last `STS.128` sets a read scoreboard that the next instruction waits on before the first clock sample ([13.3](13.3.73/xcta-proxy-cal_entry.sass#L397), [12.9](12.9.86/xcta-proxy-cal_entry.sass#L385)). The copy issues after the second sample. The reported two-cycle delta is therefore not the full store-to-copy gap, and the scoreboard dependency does not establish that the store drained or explain why the calibration failed.

**What a working entry calibration needs.** First reproduce OLD words in the same actor's copy after its NEW writes with no fence, wait or handoff, with no bad patterns and audited SASS that preserves the access order without a hidden drain. A firing short baseline alone is not enough: the stale window must remain observable in each matched no-handoff delay arm over the relevant handoff latency range, especially after the peer fence's added latency in `rq_entry`. To isolate that fence, the relaxed no-fence handoff must still fire comparably to its own delay arm, and the actor-fenced control must stay clean. Then a clean `rq_entry` handoff against its firing delay can show a peer effect; comparable firing in both `rq_entry` arms against a firing bare comparison and a clean local control can show a failure to order. Compare each build separately, using the planned `(1 − p)^n < 0.01` rule for a zero arm against a firing comparator (`p` fired-trial fraction, `n` zero-arm trials, same bucket for across-row comparisons) or a two-sided Fisher exact test at `p < 0.01` for two firing arms. Even a successful relaxed probe would address the mechanism, not PTX's causal witness: relaxed handoff supplies no causality order, and one CTA per SM does not separate CTA scope from SM scope. The release variant also has the actor's `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR`; a peer-fence test needs a comparator that does not already order the accesses on its own.

**Files.** The [test source](source/xcta-proxy/run.sh) is archived here from `604c30078` (not on main), with the [shared runner](source/common/run.inc) and [driver header](source/common/driver.hpp) it uses. The [cleaned aggregate output](xcta.out) replaces only the assembler installation paths with version labels, preserving raw line numbers. The two version directories contain the original `.out`, `.audit` and `.sass` for every row and the toolchain banners. The [SHA-256 manifest](sha256.txt) covers each source and run artifact.
