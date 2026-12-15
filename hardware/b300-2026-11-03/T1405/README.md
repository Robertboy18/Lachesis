# T1405 (bulk copy after fused `arrive.expect_tx`, B300): inconclusive

**Result.** Whether a bulk copy's receipt can precede its thread's earlier fused `mbarrier.arrive.expect_tx` remains unresolved. `expect_early`, `expect_late` and `bulk_expect` all returned high word `7ffff800` in 6,144 of 6,144 pooled trials, while their low words were ptxas register contents. The `UBLKCP` issued immediately after the fused arrival, with no wait that separates the two receipts.

**Machine and tests.** B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4, November 20–21, 2026. `receipt-order` modes 10–12; quiet and flooded rows exited 0. Status is `inc`: the token signatures overlap, so a successful final phase cannot identify which receipt landed first.

**SASS.** The fused arrival is `SYNCS.ARRIVE.TRANS64` at `0x1e0`, followed by `UBLKCP.S.G` at `0x1f0` in `bulk_expect`; the comparison rows use the same token and copy forms without a separating wait.

**Caveat.** This is not a null result. A token or control that distinguishes the fused expectation from the bulk receipt is still needed.

**Files.** `run/`: the raw outputs of HWTEST1 and HWTEST2, quiet and flooded (`receipt-order-flood0.txt`, `receipt-order-flood1.txt`), and each run's `status.txt`. The driver JIT links each row inside the harness and prints its log only on failure, so these are also the build logs. `sass/`: each row's exact PTX (the preprocessed probe as run) and the driver JIT's SASS (`cuobjdump -sass`); HWTEST1's and HWTEST2's are byte-identical wherever both ran, so one copy is kept. `sha256.txt`: each file's hash and source. Cubins are not filed: the SASS carries every instruction word. The probe has since been corrected (see [T1402](../T1402/README.md)); these rows do not use the commit it fixes.
