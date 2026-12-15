# issuer-store-proxy (B300)

Does a bulk copy's completion, observed by a cluster peer's acquiring wait, make the issuer's earlier global stores visible to the peer's later loads when the peer runs a proxy fence (`fence.proxy.async`, or `.global`) after its wait instead of T300's `fence.acq_rel.cluster`? PTX says the copy's complete-tx does not transitively order its issuer's prior instructions ([S:7240–7244](../../../reference/ptx-isa-9.4.txt#L7240)). The result is [T1500](../../b300-2026-12-10/T1500/README.md); its litmus test is `litmus/async/bulk-completion-not-issuer-store-cluster-peer-proxy-fence.litmus`.

The harness is T300d's (two-CTA clusters, one CTA per SM by 120 KiB of dynamic shared memory, a per-instance two-thread rendezvous and random delays up to 2,048 cycles, eight fresh 128-byte lines per instance, a `.cg` store flood from seven warps on the issuer's SM), cut to its store arms. Rank 0's lane 0 stores 2 to the eight words, optionally runs `fence.acq_rel.cluster`, then issues a 16-byte `cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes` into rank 1's shared memory on rank 1's barrier, which rank 1 armed for 16 bytes. Rank 1's lane 0 spins on `mbarrier.try_wait.parity.acquire.cluster`, runs the row's fence, loads the eight words and counts those not 2. Each row runs 7 launches × 74 clusters × 2,000 instances (8,288,000 words).

| Row | Issuer fence | Observer fence | Accesses | Role |
|---|---|---|---|---|
| `W_COPY` | none | `fence.acq_rel.cluster` | `.relaxed.gpu` | calibration: T300's own arm; must miss, else the run is void |
| `W_PROXY` | none | `fence.proxy.async` | `.relaxed.gpu` | question |
| `W_PROXY_G` | none | `fence.proxy.async.global` | `.relaxed.gpu` | question |
| `W_NONE` | none | none | `.relaxed.gpu` | question |
| `W_FENCE_CL` | `fence.acq_rel.cluster` | `fence.acq_rel.cluster` | `.relaxed.gpu` | control: T300's W_FENCE_CL, 0 there beyond a matched delay (T300f) |
| `W_FENCE_CL_PROXY` | `fence.acq_rel.cluster` | `fence.proxy.async` | `.relaxed.gpu` | question |
| `WEAK_PROXY` | none | `fence.proxy.async` | weak `st.global`, `ld.global` | question |
| `WEAK_FENCE_CL_PROXY` | `fence.acq_rel.cluster` | `fence.proxy.async` | weak | question |
| `W_FENCE_CL_NONE` | `fence.acq_rel.cluster` | none | `.relaxed.gpu` | question |
| `W_FENCE_CL_PROXY_G` | `fence.acq_rel.cluster` | `fence.proxy.async.global` | `.relaxed.gpu` | question |
| `W_DELAY1024_NONE` | a 1,024-cycle `clock64` spin | none | `.relaxed.gpu` | matched delay for the issuer fence |
| `W_DELAY4096_NONE` | a 4,096-cycle `clock64` spin | none | `.relaxed.gpu` | matched delay for the issuer fence |

The question rows without an issuer fence are hardware-decided: stores set no result scoreboard, and on the unfenced path the eight `STG`s reach `UBLKCP.S.G` with no fence between, the only waits there being on the stores' operand reads and a constant load (check `test.sass`); the spin rows put a `CS2R SR_CLOCKLO` loop there, waiting on no store. Under ptxas 13.3, `fence.proxy.async` lowers to `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; FENCE.VIEW.ASYNC.S` and `fence.proxy.async.global` to `FENCE.VIEW.ASYNC.G` alone; the weak loads do not wait on the proxy fence's scoreboard, the strong ones do. The observer fences have no matched delay: a difference between them may be the membar's latency. The issuer fence's own latency is not measured here (T750 and T752 saw `fence.acq_rel.cluster` take 4,366–10,155 cycles on a loaded B300), so the spin rows bound a delay explanation only up to 4,096 cycles.

```sh
OUT=<new absolute directory> ASSEMBLE_ONLY=1 hardware/tests/issuer-store-proxy/run.sh   # build and SASS only
CUDA_VISIBLE_DEVICES=<one B300> OUT=<new absolute directory> hardware/tests/issuer-store-proxy/run.sh
```

`run.sh` builds with `nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a` (CUDA 13.3 by default, `CUDA_HOME` to change), writes `test.sass` and the intermediate files to `OUT`, then runs, saving `gpu.txt` and `out.txt`. A run takes seconds.
