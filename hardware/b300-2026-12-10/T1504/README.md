# T1504 (B300): the proved last-arriver counter sums every partial in every launch, to 65,536 CTAs; of its six broken copies only the wrong last-arriver test fails, under traffic or a delayed writer: right copy HW0, `last-test-minus-two` HW+, the others hidden

**Question.** `Lachesis/Tests/LastArriver.lean` (with `LastArriverExec.lean`) proves its `text` for every one-dimensional launch of `G < 2^31` CTAs of up to 1,024 threads: thread 0 of CTA `c` copies `inp[c]` to `partial[c]`, runs `fence.acq_rel.gpu`, `atom.relaxed.gpu.global.add.s32` of 1 on a zeroed counter and `fence.acquire.gpu`; the thread whose atom returned `G − 1` sums `partial[0 … G−1]` in index order with `add.rn.f32` from `+0` and stores it to `out` (`output`: `out` is that left fold over the inputs; `no_fault`, `hang_free`). Does the machine give another sum? Which of the six `expect bad` litmus twins (`litmus/memory/counter-kernel-*`) fail on it?

**Program** (`hardware/tests/toy-kernels/`). `ptx/counter.ptx` is the text, unchanged. Each launch gets new inputs (random finite floats of mixed sign and exponent), its partials poisoned with a NaN (`0x7fc0dead`), the counter zeroed and `out` set to `0xDEADBEEF`; the host computes the fold with IEEE single adds and compares bits. The partials (`partial[j] = inp[j]`) and the counter (`G` after the launch) are checked too. `ptx/lit-*.ptx` are the litmus programs as their files state them (2 CTAs, integer adds, inputs 1 and 2, `out = 3`); `ptx/twin-counter-kernel-*.ptx` the six twins' one-line edits applied to the text (`twins.py`); `-ctadelay2000` adds a spin of `2000 × %ctaid.x` cycles before the partial's store, so CTA `c` stores and arrives late by `c`. `--traffic 1` rows run a global load/store flood from every SM throughout; the `traffic` set runs the text and all six twins beside it at `G` 2 (50,000 launches), 3 (20,000), 148 (10,000) and 4,096 (1,000). Harness: T1501.

**Runs.** December 10, 16:16–16:43 and (the `traffic` set) 16:58–17:13 EST, GPU 0 (driver 620.70.10), backfill beside other users' processes. ptxas 13.0–13.3 for `sm_103a` give one SASS for the text and for each twin, so they ran from the 13.3 build; 12.9 refuses `.version 9.0`.

**Result.**

| Program | Launches | `out` words wrong | Partial and counter words (wrong) |
|---|---|---|---|
| `counter` (the proved text): `G` 1, 2, 3, 64, 148, 1,024, 4,096, 65,536; blocks 1, 32, 1,024 | 862,225 (21,025 beside the flood) | 0 of 862,225 | 228,128,825 (0) |
| `counter-traffic` (the text beside the flood), `G` 2, 3, 148, 4,096 | 81,000 | 0 | 5,817,000 (0) |
| `counter-ctadelay2000` (the text, writers delayed: control), `G` 2, 3, 148 | 42,000 | 0 | 438,000 (0) |
| the seven litmus programs as stated (right copy and six twins) | 5,000 each | 0 | — |
| twin `last-test-minus-two`, `G` 2–4,096, with and without the flood | 42,550 | 108 (all in 500 launches at `G` 2 beside the flood) | 11,440,350 (0) |
| … `-ctadelay2000` at `G` 2, 3, 148 | 42,000 | 10,000 of 20,000; 20,000 of 20,000; 0 of 2,000 | 438,000 (0) |
| … `-traffic` at `G` 2, 3, 148, 4,096 | 81,000 | 5,825 of 50,000; 1,724 of 20,000; 0 of 10,000; 0 of 1,000 | 5,817,000 (0) |
| twins `atom-cta-scope`, `nc-partial-load`, `no-acquire-fence`, `no-release-fence`, `release-fence-cta-scope`, each `G` 2–4,096 with and without the flood | 42,550 each | 0 | 11,440,350 each (0) |
| `no-acquire-fence`, `no-release-fence`, `release-fence-cta-scope` `-ctadelay2000` | 42,000 each | 0 | 438,000 each (0) |
| the same five twins `-traffic`, `G` 2, 3, 148, 4,096 | 81,000 each | 0 | 5,817,000 each (0) |

Every wrong `out` was `0x7fffffff`: the summing CTA read a partial still holding the poisoned NaN.

**SASS** (`sass-excerpts.txt`). The text: `STG` of the partial, then `fence.acq_rel.gpu` as `MEMBAR.ALL.GPU; ERRBAR; CGAERRBAR; CCTL.IVALL`, `ATOMG.E.ADD.S32.STRONG.GPU`, `fence.acquire.gpu` as `CCTL.IVALL`, and the summing loads after a branch on the atom's value. `atom-cta-scope`: `ATOMG...STRONG.SM`, otherwise the same. `release-fence-cta-scope`: `MEMBAR.ALL.CTA` alone before the atom. `no-release-fence`: nothing between the `STG` and the `ATOMG`. `no-acquire-fence`: no `CCTL.IVALL` after the atom, but the release fence's `CCTL.IVALL` still precedes it and the loads still wait for the atom's value through the branch. `nc-partial-load`: `LDG.E.CONSTANT`.

**What it shows and what it cannot.** No launch of the proved text, at any grid to 65,536 CTAs, read a partial before its store (HW0; `last-test-minus-two` fired in the same harness the same hour). `last-test-minus-two` sums when the counter shows one CTA still to come, and the machine shows it (HW+): beside the flood, or when the last CTA's store is delayed, the summing CTA reads its NaN. It did not fail at `G` 148 or 4,096, where the summing loop over `G` partials outlasts the last store. The other five never failed, beside the flood included (0 of 81,000 each where `last-test-minus-two` failed 7,549 times). Why, by their SASS: `no-acquire-fence` is hidden by the code (the release fence's L1 invalidate before the atom and the branch on its value leave no stale line to hit); `atom-cta-scope` by the machine (a `.SM`-scoped global atomic is still performed at L2: every counter ended at `G`); `nc-partial-load`, `no-release-fence` and `release-fence-cta-scope` by the machine (their code leaves the order open; presumably the partial lines are not in the summing SM's caches before its loads, and the unfenced store reached L2 before the summing CTA read it in every launch: not measured). The litmus copies at two CTAs, as stated, failed in none of 5,000 launches each.

**Caveats.** One B300, shared and time-sliced. The litmus copies use integer adds where the text uses `add.rn.f32`; the twins run on the text.

**Files.** `ptx/`, `outputs/<set>/<ptxas>/<row>.txt`, `outputs/summary.txt`, `sass-excerpts.txt`, `sha256.txt`.
