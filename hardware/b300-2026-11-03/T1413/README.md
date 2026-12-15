# T1413 (a pending query and a cross-SM bulk-copy read relay, B300): HW+; CO

**Result.** A one-shot `mbarrier.test_wait.parity` answered true for a phase closed by a peer CTA after the query thread's own later 16-byte bulk copy. The peer waited on the copy's receipt, loaded the first word of the destination, executed `fence.proxy.async.shared::cta`, and made the only `.release.cluster` arrival on the queried barrier. In the driver JIT run this happened with relaxed `.cluster`, `.acquire.cta` (identical SASS), and lane-predicated `.acquire.cluster` queries (HW+ as compiled). The unpredicated `.acquire.cluster` query was compiler-ordered (CO), with or without the pre-arrival read. The `.acquire.cta` row measures the copy relay with that query spelling, not matching cross-CTA release/acquire scopes.

**Machine and tests.** B300 SXM6 AC, 148 SMs, November 21, 2026. `query-copy-hold`, source at `24d7368b3`, `flood1`, one CTA per SM in two-CTA clusters. Only `sm_103a` driver JIT 13.4 (`cuDriverGetVersion=13040`) ran. The offline matrix is SASS-only: `sm_103a` under ptxas 12.9.86, 13.0.88, 13.1.115, 13.2.78 and 13.3.73; `sm_100a` under 13.3.73, with the same instruction encodings as `sm_103a` for these rows. There is no offline 13.4 ptxas run or disassembly in this round.

| Full JIT row (suffix `.flood1` omitted) | True / valid | Attempted | Writer timed out | Query not drained |
| --- | ---: | ---: | ---: | ---: |
| `q2_read_relaxed` | 526,707 / 677,440 | 757,760 | 80,320 | 80,320 |
| `q2_first_relaxed` (copy first) | 504,439 / 646,773 | 757,760 | 110,987 | 110,987 |
| `q2_noread_relaxed` (no read before arriving) | 534,933 / 647,570 | 757,760 | 110,190 | 110,190 |
| `q2_read_acq_cta` | 534,219 / 683,529 | 795,648 | 112,119 | 112,119 |
| `q2_read_acq_cluster` | 0 / 669,177 | 757,760 | 88,534 | 88,583 |
| `q2_read_acq_cluster_lane` | 626,681 / 798,248 | 909,312 | 111,064 | 111,064 |
| `q2_noread_acq_cluster` | 0 / 664,653 | 757,760 | 93,055 | 93,107 |

Every valid trial reported the copy's expected first word (`old`, `0x11111111`); the no-read rows still sample it after arriving. The pilot also opened the cross-SM window, with 526,771 true of 677,429 valid in `q2_read_relaxed` and 525,496 of 675,898 in `q2_first_relaxed`. Pilot and full-run counts are separate.

**SASS.** In the JIT `q2_read_relaxed` and `q2_read_acq_cta` rows, `SYNCS.PHASECHK.TRANS64` at `0x0cc0` precedes `UBLKCP.S.G` at `0x0ce0`, without a wait on its answer; `SEL` consumes the answer at `0x0d20`. In `q2_read_acq_cluster_lane` the corresponding sites are `0x0cf0`, `0x0d20` and `0x0d60`; neither the intervening `CCTL.IVALL` at `0x0d00` nor the copy waits on the query's result scoreboard (their nonzero masks wait on other scoreboards). The peer's `LDS` at `0x0a00` precedes `FENCE.VIEW.ASYNC.S` at `0x0a30` and the remote `SYNCS.ARRIVE` at `0x0a80`. In the copy-first control, `UBLKCP` at `0x0cc0` precedes `PHASECHK` at `0x0d10`.

The unpredicated `.acquire.cluster` arms in every build put a `CCTL.IVALL` that waits on the query before the copy; a direct copy wait is not needed and is not present in every build. The lane-predicated arm also waits at `CCTL.IVALL` under 12.9–13.2 (and directly at `UBLKCP` under 13.1–13.2): CO, compilation only. The lane-predicated query's result scoreboard is not waited on before the copy under ptxas 13.3 on either target, or under the driver JIT. The relaxed and `.acquire.cta` disassemblies match within every build.

**Caveat.** On the shared GPU the 10-second launch budget stopped the full relay rows after 20–24 of 256 requested launches; every recorded row exited 0. Trial-level writer/relay and drain timeouts overlap and are excluded from the valid denominator, not counted as false; no trial reported a missing role or same-SM placement. The positives establish occurrence, not an uncontended frequency, a result on other GPUs, or a hardware verdict for any compile-only build.

**Files.** HWTEST3's `query-copy-hold` run (`24d7368b3`). `run/jit.txt` is the full driver-JIT run, `run/pilot.txt` the pilot, `run/jit-sass.txt` the JIT build that dumped SASS, `run/sass-<build>.txt` the offline ptxas build logs (12.9, 13.0–13.3, and 13.3 for `sm_100a`), `run/sass-audit.txt` the control-field audit of the offline SASS, and `run/status.txt` the stages' exits. Each of these logs holds only this record's rows, cut from HWTEST3's file at its row headers; `sha256.txt` gives the original's line count and hash, and in `sass-audit.txt` the private run root is replaced by `<PRIVATE_HW>`. `sass/<row>.ptx` is each row's exact PTX, byte-identical in the JIT and every offline `sm_103a` build; `sass/100a/` holds the `sm_100a` PTX, which differs only in `.target`. `sass/<build>/` holds the SASS of each build: `jit`, `12.9`, `13.0`, `13.1`, `13.2`, `13.3` and `100a`. Cubins are not filed.
