# C70ONE

This is a compile-only check for the agreed one-block c70 build and its mini twin; it never times or launches a kernel and does not require `CUDA_VISIBLE_DEVICES`, `nvidia-smi`, or an exclusive GPU.

Run it on the cluster from this directory with CUDA 13.0 and the pinned CUTLASS 4.8.1 headers available in `hardware/tests/minitwins/`:

```sh
CUDA13=/usr/local/cuda-13.0 bash go.sh
```

`NVCC=/path/to/nvcc bash go.sh` overrides the compiler, and `OUT=/absolute/results/c70one bash go.sh` chooses the output directory.

The production source is the updated c70 example-70 mini-twin source with tile `128x128x64`, cluster `1x1x1`, 1SM schedules, and ring depths `6/2/4`; the mini twin keeps the smallest legal one-block tile `128x16x64` and short `2/2/2` rings so its stages wrap. Both builds use the recorded PTX flags: `-ptx -arch=sm_103a -std=c++17 -O3 -DNDEBUG --expt-relaxed-constexpr` with the pinned CUTLASS include path.

The script applies the recorded E-reacquire edit to the production PTX, inserting `mbarrier.try_wait.parity.acquire.cta.shared::cta.b64` immediately before each of its six `mbarrier.expect_tx` refills while preserving line order. It rejects `.cta_group::2`, 2SM or 2x1SM forms, cluster/MMA dimensions above one, and wrong mainloop depths; it also checks the mini twin's one-block markers.

Outputs are `out/c70-oneblock.ptx`, `out/c70-minitwin.ptx`, `out/sha256.txt`, `out/go.log`, and per-build logs under `out/build/`; the manifest is checked before the script exits. Expected runtime is about 5–15 minutes for the two CUTLASS PTX compilations on a cluster build node, with no GPU time.
