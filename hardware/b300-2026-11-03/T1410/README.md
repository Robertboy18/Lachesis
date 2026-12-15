# T1410 (cluster admission at reported capacity, B300): HW+

**Result.** With one CTA per SM and 231,424 shared bytes per CTA, the reported capacity `K` started together at every tested cluster size: `K = 74` for size 2, `45` for size 3, `33` for size 4 and `22` for size 6. Four repetitions of each first-wave row had exactly `K` full clusters. A grid of `K` clusters fit in 4 of 4 repetitions for every size; `K+1` gave one fitting cluster and `K` timeouts in 4 of 4 repetitions. The observed first-wave CTA counts were 148, 135, 132 and 132 for sizes 2, 3, 4 and 6.

**Machine and tests.** B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4, November 20, 2026. `cluster-admission` sizes 2, 3, 4 and 6; every row exited 0. Status is `HW+` for these resource shape and capacity observations.

**SASS.** The cluster-size binaries share the relevant control shape: `BAR.SYNC.DEFER_BLOCKING 0x0` at `0x0210` and `0x0300`, first-wave result stores at `0x04e0`–`0x04f0`, and exit paths at `0x05c0`/`0x05d0`–`0x05e0`. The size-specific difference is launch geometry, not a different synchronization sequence.

**Caveat.** The result measures these one-CTA-per-SM, 231,424-byte shapes on one B300. It does not generalize to other shared-memory footprints, cluster shapes, foreign work or machines.

**Files.** `run/`: HWTEST1's raw output and its `status.txt`; the driver JIT prints its log only on failure, so this is also the build log. `sass/`: each row's exact PTX and the driver JIT's SASS. `sha256.txt`: hashes and sources. Cubins are not filed.
