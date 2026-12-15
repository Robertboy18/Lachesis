# T1409 (`bar.warp.sync` with an exited member, B300): HW+

**Result.** `bar.warp.sync` completed for the remaining members when a named member exited first. Masks `ffffffff`, `00000003`, `80000003` and `80000001` each passed in 8 of 8 launches; the live controls stamped 1 in 8 of 8 and the remaining members recorded progress 1 with stamp 0. No row timed out or faulted.

**Machine and tests.** B300 SXM6 AC, 148 SMs, `sm_103a`, driver JIT 13.4, November 20, 2026. `warp-exited-member`; all rows exited 0. Status is `HW+` for the tested masks and compiled forms.

**SASS.** In the exit1 binaries, the named member executes `EXIT` at `0x00b0` before the masked `WARPSYNC` at `0x0130`; the remaining full-warp control reaches `WARPSYNC.ALL` at `0x02a0` and exits at `0x02c0`. The full-mask exit1 form has the corresponding `EXIT` at `0x00b0`, `WARPSYNC.ALL` at `0x0110` and `0x0270`, and final `EXIT` at `0x0290`.

**Caveat.** This is a B300 observation for the four tested masks and does not cover other warp members, masks or GPU families.

**Files.** `run/`: HWTEST1's raw output and its `status.txt`; the driver JIT prints its log only on failure, so this is also the build log. `sass/`: each row's exact PTX and the driver JIT's SASS. `sha256.txt`: hashes and sources. Cubins are not filed.
