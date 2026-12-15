# T1437 (cross-CTA global handoff through the async proxy, B300): release gates stayed clean; cross-SM calibrations fired

**Result.** The run was gated: the question rows were not launched because the `none` release calibrations stayed clean. The table gives each executed row's launches, valid trials, stale trials and stale words. `place=0` is the cross-SM placement; `place=1` is the same-SM placement. `relaxed` and `trelaxed` are the no-release calibrations for the ordinary and tensor-copy paths; `none` and `tnone` are the corresponding `.release.gpu` and `.acquire.gpu` rows.

| row | ptxas 12.9 | ptxas 13.3 | status |
| --- | --- | --- | --- |
| `relaxed.place0` | 27,615 launches; 8,370,216,960 valid; 81,407 stale trials; 2,338,392 stale words | 26,163 launches; 7,930,109,952 valid; 67,806 stale trials; 1,982,592 stale words | `HW+` calibration |
| `none.place0` | 18,936 launches; 5,739,577,344 valid; 0 stale trials; 0 stale words | 18,954 launches; 5,745,033,216 valid; 0 stale trials; 0 stale words | `HW0` calibrated by `relaxed.place0` |
| `trelaxed.place0` | 26,044 launches; 7,894,040,576 valid; 74,274 stale trials; 2,149,248 stale words | 25,968 launches; 7,871,004,672 valid; 58,566 stale trials; 1,721,752 stale words | `HW+` calibration |
| `tnone.place0` | 19,294 launches; 5,848,088,576 valid; 0 stale trials; 0 stale words | 19,285 launches; 5,845,360,640 valid; 0 stale trials; 0 stale words | `HW0` calibrated by `trelaxed.place0` |
| `relaxed.place1` | 13,007 launches; 7,884,947,456 valid; 0 stale trials; 0 stale words | 12,903 launches; 7,821,901,824 valid; 0 stale trials; 0 stale words | `HW0` uncalibrated |
| `none.place1` | 11,092 launches; 6,724,059,136 valid; 0 stale trials; 0 stale words | 10,812 launches; 6,554,320,896 valid; 0 stale trials; 0 stale words | `HW0` uncalibrated |
| `trelaxed.place1` | 13,119 launches; 7,952,842,752 valid; 0 stale trials; 0 stale words | 13,452 launches; 8,154,710,016 valid; 0 stale trials; 0 stale words | `HW0` uncalibrated |
| `tnone.place1` | 10,797 launches; 6,545,227,776 valid; 0 stale trials; 0 stale words | 11,294 launches; 6,846,513,152 valid; 0 stale trials; 0 stale words | `HW0` uncalibrated |

All completed rows report `prime_not_old=0`, `flag_timeouts=0`, `missing=0`, `moved=0`, `moved_trials=0` and `aborted=0`. The run's preflight files assembled the question variants, but `q`, `r`, `ld`, `tq` and `tr` have no gate counts and were not run after the clean release gates. The clean rows therefore do not distinguish the writer-side proxy-fence reading from the reading in which the `.gpu` release itself drains the stores.

**Machine and tests.** B300 SXM6 AC, 148 SMs, driver 13040, `sm_100f`, with ptxas 12.9 and 13.3. The copied test places W and R in separate CTAs, primes the old line, publishes a flag, and reads the line through an async bulk copy or tensor copy after the flag poll.

**Status.** The cross-SM no-release stale reads are `HW+`; the cross-SM release rows are `HW0 calibrated`. The same-SM zero rows are `HW0 uncalibrated` because their matching no-release calibrations also had zero stale trials. No question-row verdict is filed.

**Open questions.** Whether W's `fence.proxy.async.global` changes the cross-CTA copy when the release gate is made to fire; whether the reader-side fence variants change it; and whether the same-SM zero rows can be calibrated with a firing same-SM no-release row.

**Files.** Today's run folders: `pxg/` contains the copied test; `pxg-results/` contains the two gate logs, the 13.2 and 13.3 preflight logs, and retained SASS.
