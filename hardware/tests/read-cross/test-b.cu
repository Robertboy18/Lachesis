// read-cross test-b.cu: test.cu with plain bulk stores. Every `elect.sync`-guarded
// `cp.async.bulk.tensor.3d.global.shared::cta.bulk_group` of a 4 KiB box is replaced by an `elect.sync`-guarded
// `cp.async.bulk.global.shared::cta.bulk_group [g], [s], 4096` of the same box to the same global bytes. This is the
// form of the litmus file litmus/async/bulk-store-wait-read-1-named-barrier-sibling-overwrite-not-in-copy.litmus. Rows,
// modes, counts and output are test.cu's (see there), each row name prefixed with `p`.
// Build: as test.cu (run.sh builds both).
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <vector>

constexpr int THREADS = 128, WORDS = 4096, BYTES = WORDS * 4, BOXES = 4, BOXW = 1024, TR = 32, NB = 64, BIN = 64;
constexpr int FLOOD = 8;
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { std::printf("CUDA error %s at %d: %s\n", #x, __LINE__, cudaGetErrorString(e_)); std::exit(1); } } while (0)

__host__ __device__ inline uint32_t V(int i) { return 0xA5000000u | (uint32_t)(i + 1); }
__device__ __forceinline__ long long clk() { long long c; asm volatile("mov.u64 %0, %%clock64;" : "=l"(c)); return c; }

// Box z of the global array g (4 KiB boxes), stored from shared address src.
__device__ __forceinline__ void tstore(uint32_t* g, int z, unsigned src) {
  asm volatile("{ .reg .pred ki_p; elect.sync _|ki_p, -1; @ki_p cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], 4096; }"
               :: "l"(g + (size_t)z * BOXW), "r"(src) : "memory");
}

template <int MODE>
__global__ void __launch_bounds__(THREADS) probe(uint32_t* mout, uint32_t* mscr, int D, long long* lag) {
  extern __shared__ __align__(1024) unsigned char mem[];
  const unsigned base = (unsigned)__cvta_generic_to_shared(mem);
  const int t = threadIdx.x, warp = t >> 5;
  for (int i = 0; i < TR; ++i) {
    const unsigned buf = base + (MODE == 0 ? (unsigned)(i & 1) * BYTES : 0u);
    if (warp != 0)
      for (int j = WORDS - 1 - (t - 32); j >= 0; j -= THREADS - 32)
        asm volatile("st.shared.u32 [%0], %1;" :: "r"(buf + 4u * j), "r"(V(i)) : "memory");
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    asm volatile("bar.sync 1, 128;" ::: "memory");
    if (warp == 0) {
      for (int f = 0; f < FLOOD; ++f)
        for (int k = 0; k < BOXES; ++k) tstore(mscr, (blockIdx.x * (FLOOD + 1) + f) * BOXES + k, buf + k * BOXW * 4);
      for (int k = 0; k < BOXES; ++k) tstore(mout, (blockIdx.x * TR + i) * BOXES + k, buf + k * BOXW * 4);
      if constexpr (MODE != 2) asm volatile("cp.async.bulk.commit_group;" ::: "memory");
      if constexpr (MODE != 0) {
        for (int k = 0; k < BOXES; ++k) tstore(mscr, (blockIdx.x * (FLOOD + 1) + FLOOD) * BOXES + k, base + BYTES + k * BOXW * 4);
        asm volatile("cp.async.bulk.commit_group;" ::: "memory");
      }
      const long long s = clk();
      if constexpr (MODE == 2) while (clk() - s < D) { }
      if constexpr (MODE == 3) asm volatile("cp.async.bulk.wait_group.read 0;" ::: "memory");
      else asm volatile("cp.async.bulk.wait_group.read 1;" ::: "memory");
      const long long e = clk() - s;
      if ((t & 31) == 0) lag[blockIdx.x * TR + i] = e;
    }
    asm volatile("bar.sync 1, 128;" ::: "memory");
  }
  if (warp == 0) asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
}

// One block per (cta, iteration): counts words that are V(i) (old), V(k) for k > i (fresh) or anything else (other),
// and, in the trial's wait-length bin (the issuer's clock from its last commit to the wait's exit, spin included), the
// trial and whether any word was fresh.
__global__ void check(const uint32_t* out, const long long* lag, unsigned long long* c) {
  const int trial = blockIdx.x, i = trial % TR;
  const uint32_t* w = out + (size_t)trial * WORDS;
  unsigned long long o = 0, f = 0, x = 0;
  for (int j = threadIdx.x; j < WORDS; j += blockDim.x) {
    const uint32_t v = w[j];
    if (v == V(i)) ++o; else if ((v >> 24) == 0xA5u && (int)(v & 0xFFFFFFu) > i + 1 && (int)(v & 0xFFFFFFu) <= TR) ++f; else ++x;
  }
  o = __reduce_add_sync(0xffffffffu, (unsigned)o); f = __reduce_add_sync(0xffffffffu, (unsigned)f); x = __reduce_add_sync(0xffffffffu, (unsigned)x);
  if ((threadIdx.x & 31) == 0) { atomicAdd(c + 0, o); atomicAdd(c + 1, f); atomicAdd(c + 2, x); }
  const int any = __syncthreads_or(f != 0);
  if (threadIdx.x == 0) {
    const long long b = lag[trial] / BIN;
    const int bin = b < NB - 1 ? (int)b : NB - 1;
    atomicAdd(c + 3, (unsigned long long)any); atomicAdd(c + 4 + bin, 1ull); atomicAdd(c + 4 + NB + bin, (unsigned long long)any);
  }
}

template <int MODE>
static void row(const char* name, int L, int D, int nctas, uint32_t* out, uint32_t* scr, long long* lag, unsigned long long* cnt) {
  CK(cudaFuncSetAttribute(probe<MODE>, cudaFuncAttributeMaxDynamicSharedMemorySize, 2 * BYTES));
  constexpr int NC = 4 + 2 * NB;
  CK(cudaMemset(cnt, 0, NC * 8));
  for (int l = 0; l < L; ++l) {
    CK(cudaMemset(out, 0, (size_t)nctas * TR * BYTES));
    probe<MODE><<<nctas, THREADS, 2 * BYTES>>>(out, scr, D, lag);
    CK(cudaGetLastError());
    check<<<nctas * TR, 256>>>(out, lag, cnt);
    CK(cudaGetLastError());
  }
  CK(cudaDeviceSynchronize());
  unsigned long long c[NC];
  CK(cudaMemcpy(c, cnt, sizeof c, cudaMemcpyDeviceToHost));
  std::printf("%s D=%d launches=%d trials=%llu words=%llu old=%llu fresh=%llu other=%llu trials_fresh=%llu\n", name, D, L,
              (unsigned long long)L * nctas * TR, (unsigned long long)L * nctas * TR * WORDS, c[0], c[1], c[2], c[3]);
  std::printf("%s D=%d wait_bins(bin=%d cycles, trials/trials_fresh):", name, D, BIN);
  for (int b = 0; b < NB; ++b) if (c[4 + b]) std::printf(" %d:%llu/%llu", b, c[4 + b], c[4 + NB + b]);
  std::printf("\n"); std::fflush(stdout);
}

int main(int argc, char** argv) {
  const int L = argc > 1 ? std::atoi(argv[1]) : 16;
  const char* only = argc > 2 ? argv[2] : nullptr;
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0));
  if (p.major < 9) { std::printf("SKIP: needs sm_90 or later\n"); return 0; }
  int drv = 0; CK(cudaDriverGetVersion(&drv));
  const int nctas = p.multiProcessorCount;
  uint32_t *out, *scr; long long* lag; unsigned long long* cnt;
  CK(cudaMalloc(&out, (size_t)nctas * TR * BYTES)); CK(cudaMalloc(&scr, (size_t)nctas * (FLOOD + 1) * BYTES));
  CK(cudaMalloc(&lag, (size_t)nctas * TR * 8)); CK(cudaMalloc(&cnt, (4 + 2 * NB) * 8));
  std::printf("read-cross test-b (plain bulk stores): device %s SMs %d driver %d runtime %d ctas %d threads %d iterations %d flood %d x 16 KiB\n", p.name,
              p.multiProcessorCount, drv, CUDART_VERSION, nctas, THREADS, TR, FLOOD);
  auto want = [&](const char* n) { return !only || !std::strcmp(only, "all") || !std::strcmp(only, n); };
  for (int D : { 0, 256, 512 }) if (want("pcal")) row<2>("pcal", L, D, nctas, out, scr, lag, cnt);
  if (want("pq")) row<1>("pq", L, 0, nctas, out, scr, lag, cnt);
  if (want("pc70")) row<0>("pc70", L, 0, nctas, out, scr, lag, cnt);
  if (want("pref")) row<3>("pref", L, 0, nctas, out, scr, lag, cnt);
  for (int D : { 768, 1024, 1536 }) if (want("pcal")) row<2>("pcal", L, D, nctas, out, scr, lag, cnt);
  std::printf("done\n");
  return 0;
}
