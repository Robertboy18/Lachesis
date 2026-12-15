# T1411 (fresh-barrier parity queries with transaction debt, B300): HW+

**Result.** A fresh barrier's parity-1 query answered true while parity 0 answered false in every row: `[test0, test1] = [0, 1]` in 512 of 512 trials for `zero_debt`, `expected_16`, `expected_16_arrived` and `early_complete_minus16`. The parity-1 `try_wait` also answered true. After each row's sample-dependent balancing, phase 0 completed and the parity-1 query was false.

**Machine and tests.** B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4, November 20, 2026. `fresh-parity-debt`; all rows exited 0. Status is `HW+` for the listed no-debt, positive-debt and negative-debt forms.

**SASS.** `zero_debt` samples phase 0, phase 1 and `TRYWAIT` at `0x150`–`0x190`, performs `RED.A0TR`, `RED.A0TX` and `A1T0` at `0x200`–`0x220`, then repeats the query at `0x250`–`0x270`. The debt variants use the same phase-query and arrival sequence at `0x1d0`–`0x2f0`.

**Caveat.** The synchronized pre-samples and post-balance controls validate the row protocol, but the run does not measure an unlisted transaction count or a different barrier lifetime.

**Files.** `run/`: HWTEST1's raw output and its `status.txt`; the driver JIT prints its log only on failure, so this is also the build log. `sass/`: each row's exact PTX and the driver JIT's SASS. `sha256.txt`: hashes and sources. Cubins are not filed.
