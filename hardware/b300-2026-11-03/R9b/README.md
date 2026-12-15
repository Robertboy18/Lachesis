# R9b (load buffering through a bulk store, redesigning R9): result

R9 (pool README, "R9 (inconclusive)") could not tell whether a `cp.async.bulk` store may be performed before an earlier load of the same thread returns: its one-sided harness's plain-store control was also null. R9b asks it on T129c's harness (`../T129/`), where load buffering appeared through a remote arrive and through a bulk copy's completion.

Run on <b300-node> GPU 7 (B300, sm_103a, CUDA 13.3), built with `nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a` (no warnings). `test.cu` is the measuring session's redesign; raw output `out.txt`, SASS `test.sass`. It completed under a 1,200 s kill, with a sanity kernel before and after. A fresh critic reviewed it before it ran; it found no bug and asked for the STORE comparator, which was added.

**Shape.**
- T129c's harness: 74 two-CTA clusters, one CTA per SM. The issuer's lane 0 makes eight `ld.relaxed.gpu` loads of fresh lines while seven pressure warps flood its SM with `.cg` loads. Waits are bounded at 5 ms, and a failing cluster ends its launch.
- New arms, in which the observer polls a fresh global line Y (`ld.acquire.gpu`) until it is nonzero, then stores 1 to the loaded lines:
  - **BULK:** after its loads, the issuer bulk-stores a nonzero 16-byte tag from its shared memory into Y (`cp.async.bulk.global.shared::cta.bulk_group`, committed, not waited). The tag was written and proxy-fenced once at kernel start.
  - **BULK_DEP:** the same, with Y's address depending on the loaded values.
  - **STORE:** the same observer path, with the tag written by a plain `st.relaxed.gpu`.
- T129c's three arms are repeated (COPY, COPY_DEP, ARRIVE). A weak word is an issuer load returning the observer's later store.

**SASS.**
- The loads are `LDG.E.STRONG.GPU` on scoreboard 5 (0x0a90, 0x0ab0–0x0b10; 0x0aa0 is an `LDC`).
- BULK's `UBLKCP.G.S` (0x0d30) and STORE's `STG.E.STRONG.GPU` (0x0f50) have empty wait masks.
- No instruction on either path waits on scoreboard 5 before them. BULK's path waits at 0x0b20 [2], 0x0bc0 [1,3,4], 0x0c70 [2] and 0x0cf0 [1]; STORE's at 0x0b20 [2] and 0x0f30 [1,3,4]. Scoreboards 1, 3 and 4 are the eight loads' read scoreboards: the `LEA` at 0x0bc0 and 0x0f30 overwrites the loads' address registers.
- BULK_DEP's address arithmetic (0x0bf0) waits on scoreboard 5.
- COPY's `UBLKCP.S.G` (0x0ee0) and ARRIVE's bare `SYNCS.ARRIVE.TRANS64.RED.A1T0` (0x0b50) are as in T129c.

| arm | valid instances | issuer words returning the observer's later store | valid instances with any |
|---|---|---|---|
| BULK (the question) | 1,417,862 | **2,191,718 of 11,342,896 (19%)** | 991,232 (70%) |
| STORE (comparator, plain store, same observer) | 939,617 | **0 of 7,516,936** | 0 |
| BULK_DEP (negative control) | 915,604 | 0 of 7,324,832 | 0 |
| ARRIVE (relaxed remote arrive) | 1,230,152 | 9,834,738 of 9,841,216 (99.9%) | 1,229,455 |
| COPY (T129's question, rerun) | 1,040,612 | 3,468,992 of 8,324,896 (42%) | 1,022,792 |
| COPY_DEP | 1,138,034 | 0 of 9,104,272 | 0 |

No cluster had both CTAs on one SM. As in T129c, many clusters failed: the earliest failing iterations again cluster near multiples of about 216. So only 31–48% of instances per arm are valid. The rates are over valid instances, a non-random slice, and are not strictly comparable across arms. A valid instance is self-contained, so its weak words are genuine.

**Licenses.**
- **R9 is answered.** A 16-byte bulk store to global memory, issued after eight loads and with no wait on them, was observed by another CTA (through its data) before those loads returned, in 19% of words and 70% of valid instances. The observer's later store reached the loads.
  - So a bulk store may be performed before its issuer's earlier loads return: load buffering through an asynchronous store.
  - PTX orders asynchronous operations "after prior instructions in the same thread" while keeping them out of program order (S:7228–7230). If that order is like program order, which does not forbid load buffering between independent accesses (S:7506–7533), this result is permitted. If it means performed after, the result contradicts the text, and a model taking the hardware's side must record the departure.
  - It rejects any meaning in which an asynchronous operation is performed only after its issuer's earlier accesses. T129 rejected the same through the copy's `complete_tx`.
- **Against a plain store on the same path, 0.** The same loads, followed by a plain `st.relaxed.gpu` of the tag with no wait (0x0f50), were never overtaken: no load returned the observer's store (0 of 7.5M words).
  - A weak word needs a load served later than the tag's arrival plus the observer's reaction, so this zero bounds how far the plain store can lead the loads; it does not show the order.
  - Inferred, not shown: the plain store leaves the SM behind the queued loads, while `UBLKCP` and the arrive do not. That the loads were queued in the SM is the harness's premise (seven pressure warps of `.cg` loads), not a measurement.
  - R6, T028 and T124 show plain-store load buffering between SMs in other harnesses (R6 found single digits per 30.3M under a load flood), so this zero describes this load-flood regime, not plain stores in general.
- For a model, the contrast matters. A rule admitting load buffering for plain stores (R6) does not by itself cover an asynchronous store that bypasses a queued load. In this load-flood regime the bulk store overtook (19% of words) where a plain store on the same observer path never did.
  - Only BULK and STORE share an observer path; ARRIVE and COPY observe through an mbarrier wait.
  - The same ARRIVE code gave 65% in T129c and 99.9% here, so rates across these arms are not a ranking.
- BULK_DEP and COPY_DEP gave 0, as their dependency requires.

**Limits.**
- One store size (16 B), shared source, global destination.
- The observer reads the stored data, not a completion.
- Many instances are invalid, with a cause not established (see T129).
  - BULK had three failure-free launches (444,000 valid instances), so at least 547,232 of its weak instances came from launches that had failures; STORE had none of either.
  - The difference is too large for selection alone, but the slices are not matched by iteration or cluster, and weak counts per launch were not recorded.
- B300 (sm_103a) only. It is built for the H200 (on Delta) and queued there.
- The as-run build line is the one above; the comment in `test.cu` still shows T129's.
