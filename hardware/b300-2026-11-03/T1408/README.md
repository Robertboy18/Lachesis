# T1408 (effect after `bar.arrive 1, 64`, B300): CO

**Result.** Lane 1's store, bulk copy or tensor TMA load after `bar.arrive 1, 64` was never observed while lane 0 still waited: 0 of 1,536 trials for each effect. The same effects placed before the wait were observed in 1,536 of 1,536 trials for each effect. The tensor rerun's `early1` control produced `00000001 00000001 00000001 5a5a5a5a` in 1,536 of 1,536 trials.

**Machine and tests.** B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4, November 20–21, 2026. `bar-arrive-return` store, bulk and tensor rows; every successful row exited 0. Status is `CO`: ptxas supplies the rendezvous in the tested binaries.

**SASS.** All three early0 forms emit `WARPSYNC.ALL` at `0x3f0`, `BAR.ARV 0x1, 0x40` at `0x400`, then the measured effect: `STS` at `0x310` for store, `UBLKCP.S.G` at `0x440` for bulk, and `UTMALDG.1D` at `0x440` for tensor. The observer's true `PHASECHK` follows at `0x610`–`0x630`.

**Caveat.** `BAR.ARV` alone remains untested because the compiler-emitted `WARPSYNC.ALL` precedes it. The tensor rerun changed only map alignment/address preparation; its relevant SASS is byte-identical to the earlier tensor build.

**Files.** `run/`: the raw outputs of HWTEST1 (store and bulk rows; its tensor rows failed in `cuTensorMapEncodeTiled`, `row_exit=1`, before launching) and of HWTEST2's tensor rerun, with each run's `status.txt`; the driver JIT prints its log only on failure, so these are also the build logs. `sass/`: each row's exact PTX and the driver JIT's SASS; the tensor rows' PTX differs between the runs (HWTEST2's `.align 128`, no `cvta`), so both are kept with run prefixes, while their SASS is byte-identical and kept once. `sha256.txt`: hashes and sources. Cubins are not filed.
