# T1406 (bulk copy after standalone `expect_tx`, B300): HW0 uncal., delay?

**Result.** A bulk copy issued immediately after a standalone `mbarrier.expect_tx` on a phase owing 16 bytes never closed that phase before the expectation: 0 of 6,144 trials. The matching drained control closed in 6,144 of 6,144 trials.

**Machine and tests.** B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4, November 20–21, 2026. `receipt-order` modes 15 and 16, quiet and flooded, in HWTEST1 and HWTEST2. Every row printed `row_exit=0` except HWTEST1's quiet `bulk_split_expect`, whose result line printed before the sweep's outer timeout (exit 124) cut it, so its exit is not recorded; its 1,536 trials are in the count. Status is `HW0 uncal., delay?`: the positive control did not establish a hardware window for the zero.

**SASS.** The standalone expectation is `SYNCS.ARRIVE.TRANS64.RED.A0TR` at `0x210`, followed immediately by `UBLKCP.S.G` at `0x220`; the repair arrivals and the final `PHASECHK` are at `0x280`–`0x2f0`.

**Caveat.** The zero rejects no hardware behavior beyond this measured compiled sequence. A delay-matched or otherwise firing control is needed before treating it as a hardware absence.

**Files.** `run/`: the raw outputs of HWTEST1 and HWTEST2, quiet and flooded (`receipt-order-flood0.txt`, `receipt-order-flood1.txt`), and each run's `status.txt`. The driver JIT links each row inside the harness and prints its log only on failure, so these are also the build logs. `sass/`: each row's exact PTX (the preprocessed probe as run) and the driver JIT's SASS (`cuobjdump -sass`); HWTEST1's and HWTEST2's are byte-identical wherever both ran, so one copy is kept. `sha256.txt`: each file's hash and source. Cubins are not filed: the SASS carries every instruction word. The probe has since been corrected (see [T1402](../T1402/README.md)); these rows do not use the commit it fixes.
