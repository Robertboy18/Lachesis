# T1545 (B300): R5 / `alloc_store_dpa` (D-PA). Does the paired `cta_group::2` allocation's hand-over order the even CTA's pre-alloc remote store before the odd CTA's post-alloc load? The odd's load never read the even's store stale (0 of 100,000 per arm, ptxas 13.3.73 and 12.9.86, relaxed and weak stores, with and without an even-side backlog), so **D-PA certifies nothing the B300 broke**; but a no-hand-over control at a delay matched to the allocation's latency also read 0 stale, while the same control at near-zero delay read 3.57% stale (13.3) to 99.995% (12.9): the even's remote store lands within ~256–512 cycles, inside the paired allocation's ~614–1561-cycle latency, so the zero is explained by elapsed time, not shown to be the hand-over's order. **HW0 cal., delay?** — D-PA is not refuted (the store was never overtaken) but its order is not separated from delay; the narrower unit-carried hand-over is not forced by evidence.

**Question.** The paired-CTA design's **D-PA** reading (`alloc_store_dpa`) makes the `cta_group::2` allocation's hand-over a cluster release and acquire, so everything the even CTA did before its paired `tcgen05.alloc` is ordered before everything the odd CTA does after its own. PTX orders nothing there: the base is handed over a hidden mbarrier of unknown semantics ([tcgen05-alloc.md](../../index/tcgen05-alloc.md), T294). The design marked D-PA looser and provisional on this run: "Never stale with the calibration firing: D-PA is backed as a provisional order (one machine). Stale: D-PA is refuted, and the hand-over becomes the narrower unit-carried form."

**Program** ([alloc_store_dpa.cu](../../tests/alloc-store-dpa/alloc_store_dpa.cu), [v2](../../tests/alloc-store-dpa/alloc_store_dpa_v2.cu), [drive.sh](../../tests/alloc-store-dpa/drive.sh), [README](../../tests/alloc-store-dpa/README.md)). A cluster of two CTAs (rank 0 even, rank 1 odd), one warp each; `X` is a word in the odd CTA's shared memory, written remotely by the even via `mapa.shared::cluster`. Each of 100,000 trials: the odd resets `X = 0`; `barrier.cluster` (the rendezvous, *before* the store); then —
- **REAL**: even thread 0 stores `X_odd = tag` (`st.relaxed.cluster.shared::cluster`); the warp runs `tcgen05.alloc.cta_group::2`; the odd's `alloc` waits for the even's hand-over; the odd loads `X`; both free. Fresh = it read `tag`; stale = it read `0` or an old tag.
- **CAL** (spin `S`): no paired allocation; the even stores `X_odd = tag`; the odd spins `S` cycles then loads `X`. The only synchronization is the pre-barrier, before the store, so the store→load race is open. A spin matched to REAL's odd-load time is the delay control.

The odd records, per trial, whether the load was stale and the clock offset `dclk` of the load from a common post-barrier start, so REAL's timing can be matched. The SASS puts the even's store (`@!P1 ST.E.STRONG.GPU`, addr 0x350) before its `UTCATOMSWS.2CTA.FIND_AND_SET` (0x430) and the hand-over `SYNCS.ARRIVE` (0x5c0), and the odd's load (`LDS`, 0x810) after the pickup `SYNCS.PHASECHK.TRANS64.TRYWAIT` (0x6b0), so the hand-over edge sits between the store and the load as required ([sass-excerpts.txt](sass-excerpts.txt)).

**Result** (100,000 trials per arm; GPU 4 as backfill through the board). `dclk` is the odd-load offset from the post-barrier start.

| Build / arm | stale | % | odd-load dclk (mean / min) |
|---|---:|---:|---|
| **13.3.73 REAL** (relaxed store) | 0 | 0.0000 | 617 / 617 |
| 13.3.73 CAL spin 0 | 3571 | 3.5710 | 119 / 119 |
| 13.3.73 CAL spin 256 | 0 | 0.0000 | 409 / — |
| 13.3.73 CAL spin 512 (≈ REAL's dclk) | 0 | 0.0000 | 641 / — |
| 13.3.73 CAL spin 1024 … 16384 | 0 | 0.0000 | 1163 … |
| **12.9.86 REAL** (relaxed store) | 0 | 0.0000 | 1561 / 614 |
| 12.9.86 CAL spin 0 | 99995 | 99.9950 | 210 / 113 |
| 12.9.86 CAL spin 256 | 0 | 0.0000 | 889 / 385 |
| 12.9.86 CAL spin 512 (≈ REAL's min dclk) | 0 | 0.0000 | 1333 / 623 |
| 12.9.86 CAL spin 1024 | 0 | 0.0000 | 2302 / 1133 |
| **13.3.73 REAL weak store, backlog 0** | 0 | 0.0000 | 642 / 642 |
| 13.3.73 REAL weak store, backlog 256 | 0 | 0.0000 | 3395 / 3393 |
| 13.3.73 CAL weak spin 0, backlog 0 / 256 | 3571 / 3571 | 3.5710 | 116 / 116 |
| 13.3.73 CAL weak spin 512, backlog 0 / 256 | 0 / 0 | 0.0000 | 638 / 638 |

**What it says of D-PA.** The detector is real and strong: with no hand-over and the odd loading at once (`dclk ≈ 115`), the odd read the even's store stale in 3.57% of trials under ptxas 13.3 and 99.995% under 12.9. But the even's remote store lands within ~256–512 cycles: by `dclk ≈ 400` the no-hand-over control already read 0 stale in both builds. REAL's load comes later still (`dclk ≈ 617` under 13.3, min 614 under 12.9), because the paired allocation takes that long — so REAL reads fresh, and a **delay-matched** no-hand-over control (CAL spin 512, `dclk ≈ 623–641`) reads fresh too. The weak store (`ST.E`, not self-draining) and an even-side backlog of 256 weak remote stores did not extend the window at the odd's load time. So the allocation's hand-over edge, if it orders the store before the load, cannot be told from the store's own propagation finishing within the allocation's latency. **HW0 cal., delay?**

- **D-PA is sound to keep, provisionally:** the even's store was never overtaken (0 of 100,000 per arm, both builds, relaxed and weak stores), so the model's clean verdict on `alloc_store_dpa` (the odd reads the stored value) is never contradicted by the B300.
- **But its order is not demonstrated:** the delay-matched control is clean, so this run does not separate the hand-over's order from delay, and the "backed as a provisional order" half of the design's rule is met only in the weak sense that nothing was overtaken while a (not delay-matched) calibration fired.
- **The narrower unit-carried form is not forced:** the design makes it the fallback only "if R5 shows the store overtaken," which it did not. A note: `st.relaxed.cluster.shared::cluster` lowers to a GPU-scope strong, self-draining `ST.E.STRONG.GPU` under both ptxas, so on the B300 even a model-relaxed remote store drains on its own — part of why the window is shorter than the allocation.

**What stays open.** One machine, one cluster placement; no attempt extended the store's window past the allocation's latency, so an order from the hand-over is neither shown nor ruled out. A test that separated them would need the store to stay buffered longer than ~617 cycles without a self-draining store, or the allocation to complete faster than the store propagates; neither was achieved here. The H200 and A100 have no tcgen05. The 12.9 run shows larger `dclk` maxima (to ~5.0M cycles) from preemption on the shared GPU; the min `dclk` and the stale counts are unaffected.

**Files.** `outputs/run-13.3.txt`, `outputs/run-12.9.txt` (the relaxed-store arms), `outputs/v2.txt` (the weak-store / backlog arms), `outputs/gpu-13.3.txt`, `outputs/gpu-12.9.txt` (`nvidia-smi` at launch), [sass-excerpts.txt](sass-excerpts.txt), [sha256.txt](sha256.txt). Binaries and full SASS (ptxas 13.3.73 and 12.9.86, relaxed and weak) are kept with the job's raw outputs on our B300 node and hashed. Rerun: `OUT=<dir> BIN=./alloc_store_dpa.bin bash hardware/tests/alloc-store-dpa/drive.sh` on one board-held GPU. Run December 11, 2026, ~19:27–19:35 EST, B300 SXM6 AC (odd CTA on SM 143), ptxas 13.3.73 and 12.9.86, GPU 4 as backfill (driver per the node).
