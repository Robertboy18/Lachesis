# T1412 (512-column Tensor Memory grant and relaxed handoff, B300): HW0 cal.; CO

**Result.** A 512-column `tcgen05.alloc` was granted only after the co-resident holder of all 512 columns deallocated. A handoff after the grant read the holder's pre-free mark in 2,368 of 2,368 trials for both `fenced_acquire` and `relaxed`; a handoff before allocation read the holder still holding in 2,368 of 2,368 trials. The owner tuple was `[0,1,1,sm]` on all 148 SMs. Status is `HW0 cal.` for the early-grant control and `CO` for the relaxed handoff, whose SASS differs from the fenced form by one `NOP`.

**Machine and tests.** B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4, November 21, 2026. `tmem-grant-handoff`; every row printed the footprint and exited 0. The shared-memory footprint was 32 bytes and the computed per-CTA footprint `c` was 80,000 bytes.

**SASS.** The fenced and relaxed builds place the allocator's `UVIRTCOUNT.DEALLOC.SMPOOL 0x80` at `0x0920`/`0x0910`, the observer's true `SYNCS.PHASECHK.TRANS64.TRYWAIT` at `0x09b0`/`0x09a0`, and the observer's `ATOMG.E.EXCH.STRONG.GPU` at `0x1720`/`0x1710`. The holder's `BAR.SYNC.DEFER_BLOCKING 0x2` is at `0x1840`/`0x1830` before its mark read.

**Caveat.** This establishes the tested 512-column handoff and allocator gate on B300, not a general grant policy for other column counts, resident shapes or drivers.

**Files.** `run/`: HWTEST2's raw output and, as the first attempt, HWTEST1's, whose rows exited 2 at the harness's residency gate without launching (the gate HWTEST2 fixed in `7bc45ab36`), with each run's `status.txt`; the driver JIT prints its log only on failure, so these are also the build logs. `sass/`: each row's exact PTX and the driver JIT's SASS, byte-identical in both runs and kept once. `sha256.txt`: hashes and sources. Cubins are not filed.
