# T1500 (B300): a proxy fence on the waiting side does not make a bulk copy's completion carry its issuer's earlier stores; a fence by the issuer before the copy does: HW+; the issuer's fence 0, delay?

**Question.** A thread stores to global memory, then issues a `cp.async.bulk` into a cluster peer's shared memory. The peer waits for the copy's completion, then loads the stored words. T300 found the stores missed when the peer runs `fence.acq_rel.cluster` after its wait. Does `fence.proxy.async` or `fence.proxy.async.global` there change that? PTX says it should not: the copy's `complete_tx` does not transitively order its issuer's prior instructions ([S:7240–7244](../../../reference/ptx-isa-9.4.txt#L7240)). It names the issuer's release pattern before the copy as what does ([S:7162–7165](../../../reference/ptx-isa-9.4.txt#L7162)).

**Program** (`hardware/tests/issuer-store-proxy/`, T300d's harness cut to its store rows). Two-CTA clusters, one CTA per SM. Each trial has eight fresh 128-byte lines, random delays up to 2,048 cycles and a store flood from seven warps on the issuer's SM. The issuer stores to the eight words, runs the row's fence or spin, and copies 16 bytes to the peer. The peer spins on `try_wait.parity.acquire.cluster`, runs the row's fence and loads the eight words. The setup fence after `mbarrier.init` is `fence.acq_rel.cluster`, as in the litmus test.

**Runs.** December 10, 14:38–14:40 EST, GPU 3 (driver 620.70.10), beside another process (81 GB in use, 100% busy). Built for `sm_103a` by ptxas 12.9 (V12.9.86), 13.0 (V13.0.88), 13.1 (V13.1.115), 13.2 (V13.2.78) and 13.3 (V13.3.73), two runs each, 8,288,000 words per row and run.

**Result.** Words that missed the issuer's store, the lowest and highest of the ten runs:

| Row | Issuer, before the copy | Peer, after its wait | Accesses | Missed words per run |
|---|---|---|---|---|
| `W_COPY` (calibration, T300's) | nothing | `fence.acq_rel.cluster` | `.relaxed.gpu` | 45,419–173,404 |
| `W_PROXY` | nothing | `fence.proxy.async` | `.relaxed.gpu` | 46,003–198,228 |
| `W_PROXY_G` | nothing | `fence.proxy.async.global` | `.relaxed.gpu` | 270,889–975,805 |
| `W_NONE` | nothing | nothing | `.relaxed.gpu` | 268,119–1,018,603 |
| `WEAK_PROXY` | nothing | `fence.proxy.async` | weak | 90,572–400,455 |
| `W_DELAY1024_NONE` | a 1,024-cycle spin | nothing | `.relaxed.gpu` | 158,235–468,540 |
| `W_DELAY4096_NONE` | a 4,096-cycle spin | nothing | `.relaxed.gpu` | 10,029–55,533 |
| `W_FENCE_CL` (control, T300's) | `fence.acq_rel.cluster` | `fence.acq_rel.cluster` | `.relaxed.gpu` | 0 |
| `W_FENCE_CL_PROXY` | `fence.acq_rel.cluster` | `fence.proxy.async` | `.relaxed.gpu` | 0 |
| `W_FENCE_CL_PROXY_G` | `fence.acq_rel.cluster` | `fence.proxy.async.global` | `.relaxed.gpu` | 0 |
| `W_FENCE_CL_NONE` | `fence.acq_rel.cluster` | nothing | `.relaxed.gpu` | 0 |
| `WEAK_FENCE_CL_PROXY` | `fence.acq_rel.cluster` | `fence.proxy.async` | weak | 0 |

**SASS** (`sass-excerpts.txt`). In every build the rows without an issuer fence run nothing but register moves, constant loads and branches between the last store and `UBLKCP`, so the missed stores are the hardware's doing. The issuer's fence is `MEMBAR.ALL.CTA; MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; CCTL.IVALL`.

**What it shows and what it cannot.** No fence on the waiting side restored the order, proxy fences included. Fewer words are missed behind `fence.proxy.async` and `fence.acq_rel.cluster` than behind `.global` or nothing; both compile to GPU membars, so that may be their delay. The issuer's fence gave 0 in 50 rows, but the longest spin here is 4,096 cycles, so this record does not separate it from delay; T300f's spins went to 16,384 cycles. The weak rows race in PTX, so they decide no litmus test.

**Caveats.** One B300, shared. The first run of 12.9 dropped 0.2–17.8% of its trials in six rows, where a wait passed the harness's 5 ms limit; no other run dropped any. An earlier set of ten runs (`outputs/earlier/`, 14:32–14:35) had `fence.mbarrier_init.release.cluster` as the setup fence and the same outcome in every row.

**Files.** `outputs/run-<ptxas>-<run>.txt`, `outputs/gpu.txt`, `outputs/earlier/`, `sass-excerpts.txt`, `sha256.txt` (the sources).
