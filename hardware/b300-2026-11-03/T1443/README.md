# T1443 (carry-hop v2, B300): matched-delay hop rows across three toolchains

**Result.** The second carry-hop run exercised 14 rows with ptxas 13.3, ptxas 12.9, and the driver's JIT: 42 rows on one B300, 64 trials per block, 128 launches per row, 148 CTAs, and 74 two-CTA clusters for the cross-CTA rows. Every row had `other=0` and `row_exit=0`. The offline ptxas 13.3 and 12.9 rows had `sass_check=PASS`; every JIT row had `sass_check=UNDECIDED`, so JIT results are recorded but not SASS-attributed. The process ended `DONE rc=1` because the run wrapper treats an undecided audit as failure, not because a row failed.

**Status.** `HW+ · B` for the positive calibrations and the firing 2,000- and 4,000-cycle delay rows. For offline ptxas 13.3 and 12.9: `HW0 cal., beyond delay · B` for `q_mma`, `q_empty` and the matched hop rows, where the delay is elapsed time from W0's issue, not a wait after the FULL observation (see **Matched rows**); `HW0 cal., delay? · B` for `q_bulk`, which has no matched arm, `q_xcta` and the 8,000- and 16,000-cycle rows. The direct `observed` row is `HW0 cal. · B` for those two offline toolchains. The corresponding JIT rows are `inc. · B` for attribution wherever the result depends on the SASS shape. These tags use the index legend: HW+ is an observed stale word, HW0 is no stale word with the offline SASS permitting the tested shape, and `inc.` records the JIT audit gap.

**Source and procedure.** The source is six files under `hardware/tests/`, by git blob: `carry-hop/probe.ptx.in` `c715b998d440c21a2d69447306561462e2e2c693`, `carry-hop/harness.cpp` `c27f0ab5345d5724066475168f5046ce729f1050`, `carry-hop/run.sh` `6f43f0da1d124aad356ea57d000660e02b1d4dcf`, `carry-hop/audit.py` `51f20d063a1a8f566d938056b717c67a51299d21`, `common/run.inc` `1d8fcdee817b251a9139dcd2ae05796d4ce4114b` and `common/README.md` `9b6b40bbc90296da8f5eb6b145311ed304250714`. W0 is a cold 64 KiB fill into shared memory, counted on FULL; a hop warp observes FULL and signals EMPTY by an MMA-plus-commit, empty commit, or 16-byte bulk copy; the producer waits on EMPTY and issues hot W1. The matched rows interleave an even hop trial with an odd delay trial. For each odd trial, W1 issues after the preceding even trial's measured hop latency has elapsed from W0 issue, without waiting on EMPTY. Slack is W1 issue minus the hop thread's FULL-return clock; negative slack means the delay arm issued before that FULL wait returned. `checked` is the number of words sampled and `fired` is the number of trials with any W0 word left. The complete log is [`carryhw2.out`](carryhw2.out); it differs from the raw log only in the 28 offline row headers, whose `backend=` ptxas path is replaced by `ptxas-13.3` or `ptxas-12.9`.

**Run-wide controls.** Every row reported `other=0` and `row_exit=0`; the raw evidence is the row blocks in [`carryhw2.out`](carryhw2.out), lines 2–566, with the final wrapper status at line 567. `cal_mma`, `cal_match`, and `cal_xcta` fired for all three toolchains. `delay2000` and `delay4000` fired for all three; `delay8000` and `delay16000` did not. The JIT's two long delay rows also had zero W0 words, but its SASS audit remained undecided.

**Numbers: ptxas 13.3.** Each same-CTA row has `checked=9,932,111,872` and `trials=1,212,416`; each cross-CTA row has `checked=4,966,055,936` and `trials=606,208`. The cells are `w0_left; fired; hop_mean/hop_max; slack_le0`, with `—` where cross-CTA slack is not measured. In the match rows (`cal_match`, `match_mma`, `match_empty`) the log gives `hop_mean` and `hop_max` only over both arms and, per arm, latency quantiles without a mean, so their third cell is the both-arm mean and the hop/delay arms' `lat_p50` and `lat_max`. All audits in this table are `PASS`.

| Row | Numbers |
| --- | --- |
| `cal_mma` | 5,558,104,680; 1,212,416; 249/431; 1,212,416 |
| `observed` | 0; 0; 2,044/7,889; 380,154 |
| `q_mma` | 0; 0; 2,720/8,633; 0 |
| `q_empty` | 0; 0; 2,122/8,053; 0 |
| `q_bulk` | 0; 0; 2,432/8,642; 0 |
| `cal_match` | 5,556,952,600; hop/delay fired 606,208/606,208; mean 320, hop/delay p50 297/345, max 446/501; hop/delay slack_le0 606,208/606,208 |
| `match_mma` | 7,144 total; hop/delay fired 0/51; mean 2,780, hop/delay p50 2,506/2,568, max 8,980/9,042; hop/delay slack_le0 0/2,259 |
| `match_empty` | 358,528 total; hop/delay fired 0/1,979; mean 2,194, hop/delay p50 1,916/1,983, max 8,104/8,185; hop/delay slack_le0 0/132,166 |
| `cal_xcta` | 7,264,320; 15,255; 0/0; — |
| `q_xcta` | 0; 0; 0/0; — |
| `delay2000` | 158,630,608; 134,002; 2,045/2,046; 400,357 |
| `delay4000` | 17,725,584; 21,485; 4,034/4,035; 74,335 |
| `delay8000` | 0; 0; 8,051/8,052; 3 |
| `delay16000` | 0; 0; 16,046/16,047; 0 |

**Numbers: ptxas 12.9.** The checked/trial counts are the same as above. Every audit in this table is `PASS`.

| Row | Numbers |
| --- | --- |
| `cal_mma` | 5,550,735,656; 1,212,416; 345/554; 1,212,416 |
| `observed` | 0; 0; 2,047/8,044; 348,614 |
| `q_mma` | 0; 0; 2,767/9,062; 0 |
| `q_empty` | 0; 0; 2,181/8,495; 0 |
| `q_bulk` | 0; 0; 2,456/8,788; 0 |
| `cal_match` | 5,556,430,392; hop/delay fired 606,208/606,208; mean 333, hop/delay p50 304/384, max 612/657; hop/delay slack_le0 606,208/606,208 |
| `match_mma` | 14,360 total; hop/delay fired 0/59; mean 2,853, hop/delay p50 2,520/2,568, max 8,242/8,301; hop/delay slack_le0 0/2,106 |
| `match_empty` | 607,160 total; hop/delay fired 0/3,008; mean 2,199, hop/delay p50 1,792/1,866, max 7,933/7,989; hop/delay slack_le0 0/175,160 |
| `cal_xcta` | 5,835,624; 13,116; 0/0; — |
| `q_xcta` | 0; 0; 0/0; — |
| `delay2000` | 157,134,336; 133,639; 2,045/2,046; 382,392 |
| `delay4000` | 16,215,744; 20,483; 4,034/4,035; 81,960 |
| `delay8000` | 0; 0; 8,051/8,052; 3 |
| `delay16000` | 0; 0; 16,046/16,047; 0 |

**Numbers: driver JIT.** The checked/trial counts are the same as above. Every audit in this table is `UNDECIDED`; the audit reports that the expected W0/W1 copy shape and hop copy could not be established, and it does not parse the JIT's SASS shape.

| Row | Numbers |
| --- | --- |
| `cal_mma` | 5,561,504,312; 1,212,416; 349/372; 1,212,416 |
| `observed` | 0; 0; 2,047/8,224; 773,952 |
| `q_mma` | 0; 0; 2,668/8,362; 0 |
| `q_empty` | 0; 0; 2,123/8,386; 0 |
| `q_bulk` | 0; 0; 2,452/8,541; 0 |
| `cal_match` | 5,564,497,528; hop/delay fired 606,208/606,208; mean 424, hop/delay p50 395/461, max 406/461; hop/delay slack_le0 606,208/606,208 |
| `match_mma` | 10,160 total; hop/delay fired 0/59; mean 2,771, hop/delay p50 2,388/2,450, max 8,731/8,806; hop/delay slack_le0 0/3,374 |
| `match_empty` | 504,448 total; hop/delay fired 0/2,889; mean 2,272, hop/delay p50 1,926/1,981, max 7,689/7,753; hop/delay slack_le0 0/78,457 |
| `cal_xcta` | 8,584,680; 20,074; 0/0; — |
| `q_xcta` | 0; 0; 0/0; — |
| `delay2000` | 191,394,808; 163,890; 2,052/751,026; 454,306 |
| `delay4000` | 12,308,872; 21,084; 4,106/686,228; 84,856 |
| `delay8000` | 0; 0; 8,050/8,054; 1 |
| `delay16000` | 0; 0; 16,045/16,049; 0 |

**Matched rows.** The following gives every arm and slack stratum. Each stratum is `interval: trials/fired/w0_left`; the hop-arm `w0_left` is zero in every stratum. The match logs are at lines 90–133, 302–345, and 484–517 of [`carryhw2.out`](carryhw2.out), and the selected `.out`, `.audit`, and `.sass` files are archived in the three toolchain directories.

| Toolchain / row | Hop arm | Delay arm |
| --- | --- | --- |
| 13.3 / `match_mma` | `[-inf,0): 0/0/0`; `[0,714): 5,702/0/0`; `[714,734): 241,993/0/0`; `[734,inf): 358,513/0/0` | `[-inf,0): 2,259/51/7,144`; `[0,714): 181,172/0/0`; `[714,734): 0/0/0`; `[734,inf): 422,777/0/0` |
| 13.3 / `match_empty` | `[-inf,0): 0/0/0`; `[0,66): 5,634/0/0`; `[66,124): 230,550/0/0`; `[124,inf): 370,024/0/0` | `[-inf,0): 132,166/1,979/358,528`; `[0,66): 74,438/0/0`; `[66,124): 4,315/0/0`; `[124,inf): 395,289/0/0` |
| 12.9 / `match_mma` | `[-inf,0): 0/0/0`; `[0,703): 3,223/0/0`; `[703,810): 54,301/0/0`; `[810,inf): 548,684/0/0` | `[-inf,0): 2,105/59/14,360`; `[0,703): 116,772/0/0`; `[703,810): 103,666/0/0`; `[810,inf): 383,665/0/0` |
| 12.9 / `match_empty` | `[-inf,0): 0/0/0`; `[0,65): 3,727/0/0`; `[65,81): 265,654/0/0`; `[81,inf): 336,827/0/0` | `[-inf,0): 175,145/3,008/607,160`; `[0,65): 11,235/0/0`; `[65,81): 1/0/0`; `[81,inf): 419,827/0/0` |
| JIT / `match_mma` | `[-inf,0): 0/0/0`; `[0,744): 3,095/0/0`; `[744,753): 235,542/0/0`; `[753,inf): 367,571/0/0` | `[-inf,0): 3,374/59/10,160`; `[0,744): 212,657/0/0`; `[744,753): 0/0/0`; `[753,inf): 390,177/0/0` |
| JIT / `match_empty` | `[-inf,0): 0/0/0`; `[0,141): 2,047/0/0`; `[141,157): 272,004/0/0`; `[157,inf): 332,157/0/0` | `[-inf,0): 78,457/2,889/504,448`; `[0,141): 76,143/0/0`; `[141,157): 0/0/0`; `[157,inf): 451,608/0/0` |

The delay arm's wait runs from W0's issue, not from the FULL observation, so the matched comparison rejects only elapsed time from W0's issue as the explanation of the hop zero, not a delay after observation. In both match rows the delay arm fired (`match_mma` 51, 59 and 59 trials, `match_empty` 1,979, 3,008 and 2,889, for ptxas 13.3, ptxas 12.9 and the JIT), every firing at slack < 0, which the hop arm never reaches (minimum slack 676, 691 and 676 in `match_mma`, 48 in each `match_empty`). At nonnegative slack the arms agree: no stratum of either arm has a W0 word, the delay arm's including 11,235–212,657 trials per row at nonnegative slack below the hop arm's 1st-percentile slack. What the matched rows show is that a refill issued after the fill was observed complete never saw W0, whether through the hop or through a matched delay. The JIT shows the same numbers, but its SASS shape is not decided.

They therefore do **not** separate the commit's carriage from a fill that had already landed when observed. Both predict the same zero after FULL: the earlier fill may already have landed when the observer's FULL wait returned, or the later commit may carry the fill's completion state; the delay arm's nonnegative strata show the zero with no wait on EMPTY at all. `observed` is a direct-refill control for the first explanation; `q_mma` and `q_empty` are commit-hop questions. The comparison therefore supports ordering beyond the matched elapsed time from W0's issue but establishes no distinct carriage rule. `q_bulk` has no matched arm, so elapsed time matched to its latency is untested for it, and `q_xcta` has no latency or slack control at all.

**Row meanings.** `cal_mma`, `cal_match`'s two arms, and `cal_xcta` place the hop before the FULL observation and demonstrate that the geometry can leave W0 over W1. `observed` waits on FULL and refills directly; it reads zero in every toolchain. `q_mma`, `q_empty`, and `q_bulk` read zero in 9,932,111,872 checks each and have no trial at slack ≤ 0 (minimum slack 678, 48 and 241 for ptxas 13.3; 689, 48 and 252 for ptxas 12.9; 676, 51 and 249 for the JIT). Every fixed delay row fires only in its `[-inf,0)` stratum and reads zero in `[0,inf)`, as the matched delay arms do, so the delay rows do not separate a q row's zero from a refill issued after the FULL observation. Unlike the matched arms, the fixed delays are not matched to a q row's latency; only the matched rows, which run `q_mma`'s and `q_empty`'s modes, compare elapsed time from W0's issue at the hop's own latency, for those two only. Comparing latencies decides nothing either: each toolchain's q maxima (8,053–9,062) exceed its `delay8000` maximum (8,052, 8,052 and 8,054), a delay that never fired. `q_xcta` reads zero against a firing cross-CTA calibration but reports no timing, so delay remains open. `delay2000` and `delay4000` fire only in negative-slack strata; `delay8000` and `delay16000` do not fire. No row produced an `other` word or nonzero exit.

**Files.** The source is the six files named above. The record archives the whole cleaned log and, for each of `13.3.73`, `12.9.86`, and `jit`, only the `.out`, `.audit`, and `.sass` files for `cal_*`, `q_*`, and `match_*` rows. No PTX or cubin is archived. [`sha256.txt`](sha256.txt) hashes the log and all 81 archived row files.

**Verification.** An independent check of this record's first version against the raw run found all 42 rows, every slack stratum, the 28 `PASS` and 14 `UNDECIDED` audits, the six source files and all 82 hashes equal to it; the reading of the matched comparison above, the strata argument, `q_bulk`'s tag, the source citation, the cleaning statement and the match rows' per-arm cells follow that check, and a second independent check recomputed from the raw log the match-row cells, the delay arms' firings, the slack minima and strata, and the q maxima against `delay8000`'s.
