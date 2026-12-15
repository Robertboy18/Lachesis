# T1550 (B300) — `mov.u64` of a `.global` variable used by a generic `ld` with no `cvta.global`: the load reads the variable, in every thread and build

**Question.** `litmus/open-faults/cvta-global-non-generic-used-generically-bad.litmus`: `mov.u64 %rd1, g; ld.u32 %r0, [%rd1];` with `.global .u32 g = 9`. `mov` gives `g`'s address as an offset in `.global`, and a memory instruction's state space must match its address operand's, "otherwise the behavior is undefined" (S:5624–5627). The generic `ld` takes it as a generic address, which maps to global memory unless it falls within the const, local or shared window (S:5656–5661). Does the generic load read `g`? The litmus file was `expect bad` with no run.

**Result.** **Yes, always.** Under ptxas 13.3, ptxas 12.9 and the driver JIT, the generic load read `g`'s current value in every one of 60,620,800 reads per build: 1,184 CTAs × 256 threads × 200 launches, each kernel's 200 launches in a module loaded fresh for it. In each module's first launch all 303,104 threads read the initializer 9; before each of the 199 later launches the host wrote a fresh odd value to `g` (`cuMemcpyHtoD` to `cuModuleGetGlobal`'s address) and every thread read it. The output buffer was reset to `0xFFFFFFFF` before each launch. Thread 0 also stored the address it loaded from, which equalled `cuModuleGetGlobal`'s address of `g` in every launch. The comparator `conv`, the same program with `cvta.global.u64` between `mov` and `ld` (PTX's defined form), gave the same counts. Status HW+.

| kernel | ptxas 13.3 | ptxas 12.9 | driver JIT |
| --- | --- | --- | --- |
| raw (the litmus program) | 60,620,800 / 60,620,800 read `g` | 60,620,800 / 60,620,800 | 60,620,800 / 60,620,800 |
| conv (`cvta.global` first) | 60,620,800 / 60,620,800 | 60,620,800 / 60,620,800 | 60,620,800 / 60,620,800 |

**SASS** ([sass.txt](sass.txt), whole). Under both ptxas 13.3.73 and 12.9.86, `raw` and `conv` compile to identical code: `LDC.64 R2, c[0x4][RZ]` (the address of `g` from the constant bank), then `LD.E R3, desc[UR4][R2.64]`, a generic load. The `cvta.global.u64` emits nothing: `mov.u64 %rd, g` and `cvta.global.u64` of it are the same register, as our check found. The address thread 0 stores is a second `LDC.64 R4, c[0x4][RZ]` in both kernels. The driver JIT's cubin, written by `cuLink` from the same PTX, forms the address as a `UMOV UR6, 0x0; UMOV UR7, 0x0` pair (filled in by a relocation when the module loads) and reads it with the same generic `LD.E`.

**Reading.**
- On the B300 the global window starts at generic address 0: a `.global` address is its own generic address, so the generic load reads the variable PTX calls it undefined to read this way.
- FA4's own LSE stores rely on the same identity in the other direction: a host pointer from `param_4` (K:fa4-1cta:39) reaches `st.global.b32` at K:fa4-1cta:5452 through two `add.s64`, with no `cvta.to.global`.
- Label for the litmus file: `allowed` with `reads 0 9`, the outcome a machine showed. The model's verdict at reset b3318cc37e already admits it (`evtchk`: "no fault found, outcome admitted … checked").

**Run.** 2026-12-13, 22:03 EST, our B300 node, GPU 0 (B300 SXM6 AC, UUID GPU-847c0728…), held as backfill through the agent board, pinned by UUID, inside a 128 GB `systemd-run` scope. Driver 620.70.10 (CUDA 13.5 driver API). The three images ran in about 6 s in all. The host is CUDA 13.3's driver API: `cuModuleLoadData` of the cubin, or of the PTX text for the JIT.

**Caveats.** B300 only. One variable, 4-byte aligned, in a module's `.nv.global` section. Other machines (A100, H200) and windows placed elsewhere were not run.

**Files.** [test.ptx](test.ptx) (both kernels), [host.cu](host.cu), [run.sh](run.sh), [outputs/run.txt](outputs/run.txt), [sass.txt](sass.txt), [sha256.txt](sha256.txt) (cubins and full dumps kept on the node, `<hw-outputs>/b300-2026-12-13/T1550/`).
