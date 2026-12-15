# sm_100a ptxas probes (compile only), November 4, 2026

These are compile facts, not hardware results. No machine of ours runs sm_100a, and whether an sm_100a probe counts as evidence is open (condense plan, question 2).

**Setup.**
- On <b300-node>, CUDA 13.3 (V13.3.73), each source was compiled with `nvcc -cubin -O3 -std=c++17 -gencode arch=compute_<A>,code=sm_<A>` for A = `100a`, `103a` and `90a`, then dumped with `cuobjdump -sass`.
- The sources are the as-run ones in `../T<n>/`, with the same `-DONLY` builds as the runs: T089 0–3; T111 0–7 from `test.cu` and 8–9 from `test-b.cu`. T055 (tcgen05) was built for `100a` and `103a` only.
- `probe.sh` is the script, run from a folder holding those sources. The SASS is in `sass/<A>/T<n>/`.
- `sass.py` decodes the control fields: stall = bits 41–44 of the high word, yield 45, write scoreboard 46–48, read scoreboard 49–51, wait mask 52–57. `cmp.py` compares two dumps function by function.

**Reproducibility.** The fresh `103a` builds match the retained as-run SASS exactly, in instruction text, addresses and control bits, for every probed file: T055 (both), T063, T079, T080, T089 (each variant against its kernel in the retained four-kernel dump), T101, T111 t0–t9, T122, T124 and T125.

**sm_100a against sm_103a.**
- In all 23 binaries, every memory, synchronization, collective and tcgen05 instruction is identical: the same text, the same order, the same control bits.
- 20 binaries are identical throughout. T101, T122 and T124 differ only in the scheduling of integer arithmetic (hashing and division), and T122 also in trailing padding `NOP`s.
- So under ptxas 13.3 each of the following sm_103a codegen facts holds unchanged for sm_100a:
  - **L811's fence wait.** `fence.acq_rel.cta` is `MEMBAR.ALL.CTA` followed by a `NOP` waiting on all six scoreboards (T124 `0x0810`/`0x0820`; T122 `0x05b0`/`0x05c0` and `0x09b0`/`0x09c0`). `st.release.cta` is `MEMBAR.ALL.CTA; STG.E.STRONG.SM` (T124 `0x0780`/`0x0790`). Its store waits only on scoreboard 0, which the `MEMBAR` sets; it does not wait on the load's scoreboard 5 (`0x0770`).
  - **L633.** T055 and T055b compile identically, so their tcgen05 fences emit no instruction on sm_100a either.
  - **WARPSYNC lowering.** T080, T089, T101 and T111 have the same `WARPSYNC.COLLECTIVE` paths, per-site regions and bare sites.
  - **Arrive placement.** T063 (L641's relaxed arrive at `0x5550`, ahead of the stores consuming the last two loads), T079 and T125 are identical.

**sm_90a (Hopper).** These probes were built here with 13.3; the H200 runs on Delta use nvcc 13.2, and their SASS is checked where they are filed.
- **`fence.acq_rel.cta`** gets the same waiting `NOP` (T124 `0x1540`/`0x1550`; T122 `0x05d0`/`0x05e0` and `0x17c0`/`0x17d0`). The A100's sm_80 build is the only target seen without it (`../../a100-2026-11-04/`).
- **`st.release.cta`** is the same `MEMBAR.ALL.CTA; STG.E.STRONG.SM` with no wait on the load (T124 `0x14a0`–`0x14c0`).
- **WARPSYNC lowering.** T080, T089, T101 and T111 have the same counts of each barrier, collective and `WARPSYNC` opcode as on sm_103a. T089 and T111 add one `REDUX.MAX`.
- **T063.** ptxas keeps the read-first body as a loop (128 `LDS` in the dump, against 512 fully unrolled on sm_103a).
  - At the end of each loop pass, the instructions at `0x0c50`–`0x0cb0` wait in turn on all six scoreboards.
  - Every arm's arrive comes after the loop: the relaxed arm's at `0x0da0`, the release arms' at `0x0de0`.
  - So L641's moved relaxed arrive does not occur on sm_90a. All three arms arrive after consuming their loads, as the release arms do on sm_103a.
- **T079.** As on sm_103a, the 32 `LD.E` loads end on scoreboard 5 (`0x0730`). The `.cta` arrive (`0x07e0`) and the relaxed arrive (`0x0770`) are a bare `SYNCS.ARRIVE.TRANS64.RED.A1T0` with an empty wait mask. Only the cluster-scope arrive (`0x07c0`) follows `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR`.
- **T125.**
  - Variants 0 and 1: the arrive (`0x14b0`) is predicated on lane 0 and follows the four `LDS.128` (`0x1470`–`0x14a0`) with an empty wait mask. sm_103a instead has a divergent branch before the arrive, which its README notes weakens its zeros.
  - Variant 3: the arrive (`0x1400`) precedes the loads.
  - So on sm_90a, c70's shape leaves the loads unwaited at a bare arrive with no branch in the way, which makes it a cleaner case to run on the H200.

**Limits.**
- One ptxas (13.3) and default flags. These are facts about code, not about how hardware executes it.
- A different CUDA version, or `-G` or `-lineinfo` builds, were not probed.
