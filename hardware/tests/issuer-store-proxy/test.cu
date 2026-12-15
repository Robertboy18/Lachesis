// issuer-store-proxy: does a bulk copy's complete_tx, observed by a cluster peer's acquiring wait, make the issuer's
// earlier global stores visible to the peer's later loads, with a proxy fence (fence.proxy.async) at the peer in place
// of T300's fence.acq_rel.cluster? T300d's harness (store arms only): two-CTA clusters, one CTA per SM, rank 0 stores
// 8 fresh lines then issues a 16-byte cp.async.bulk into rank 1's shared memory completing on rank 1's barrier;
// rank 1 waits (try_wait.parity.acquire.cluster), runs the arm's fence, then loads the 8 words and counts those not 2.
// PTX: the complete_tx does not transitively order the issuer's prior instructions (S:7240-7244).
// Build: nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a test.cu -o test
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cuda_runtime.h>

#define CHECK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA error %s at line %d\n", cudaGetErrorString(e_), __LINE__); return 1; } } while (0)

// Issuer modes: 0 nothing, 1 fence.acq_rel.cluster, 2 and 3 a clock64 spin of 1,024 or 4,096 cycles waiting on no store
// (T300e/f's matched delay). Observer fences:
enum { F_NONE = 0, F_ACQREL_CL = 1, F_PROXY = 2, F_PROXY_G = 3 };
struct Arm { const char* name; int issuerFence; int observerFence; int weak; };
static const Arm kArm[] = {
  {"W_COPY (calibration, T300's): 8 st.relaxed.gpu; cp.async.bulk; peer: wait; fence.acq_rel.cluster; 8 ld.relaxed.gpu", 0, F_ACQREL_CL, 0},
  {"W_PROXY (question): 8 st.relaxed.gpu; cp.async.bulk; peer: wait; fence.proxy.async; 8 ld.relaxed.gpu", 0, F_PROXY, 0},
  {"W_PROXY_G (question): 8 st.relaxed.gpu; cp.async.bulk; peer: wait; fence.proxy.async.global; 8 ld.relaxed.gpu", 0, F_PROXY_G, 0},
  {"W_NONE (question): 8 st.relaxed.gpu; cp.async.bulk; peer: wait; no fence; 8 ld.relaxed.gpu", 0, F_NONE, 0},
  {"W_FENCE_CL (control, T300's): 8 st.relaxed.gpu; fence.acq_rel.cluster; cp.async.bulk; peer: wait; fence.acq_rel.cluster; 8 ld.relaxed.gpu", 1, F_ACQREL_CL, 0},
  {"W_FENCE_CL_PROXY (question): 8 st.relaxed.gpu; fence.acq_rel.cluster; cp.async.bulk; peer: wait; fence.proxy.async; 8 ld.relaxed.gpu", 1, F_PROXY, 0},
  {"WEAK_PROXY (question, the Lean test's accesses): 8 st.global; cp.async.bulk; peer: wait; fence.proxy.async; 8 ld.global", 0, F_PROXY, 1},
  {"WEAK_FENCE_CL_PROXY (question): 8 st.global; fence.acq_rel.cluster; cp.async.bulk; peer: wait; fence.proxy.async; 8 ld.global", 1, F_PROXY, 1},
  {"W_FENCE_CL_NONE (question): 8 st.relaxed.gpu; fence.acq_rel.cluster; cp.async.bulk; peer: wait; no fence; 8 ld.relaxed.gpu", 1, F_NONE, 0},
  {"W_FENCE_CL_PROXY_G (question): 8 st.relaxed.gpu; fence.acq_rel.cluster; cp.async.bulk; peer: wait; fence.proxy.async.global; 8 ld.relaxed.gpu", 1, F_PROXY_G, 0},
  {"W_DELAY1024_NONE (matched delay): 8 st.relaxed.gpu; 1,024-cycle clock64 spin; cp.async.bulk; peer: wait; no fence; 8 ld.relaxed.gpu", 2, F_NONE, 0},
  {"W_DELAY4096_NONE (matched delay): 8 st.relaxed.gpu; 4,096-cycle clock64 spin; cp.async.bulk; peer: wait; no fence; 8 ld.relaxed.gpu", 3, F_NONE, 0},
};
enum { NARM = sizeof(kArm) / sizeof(kArm[0]) };
enum { kLoads = 8 };
static const int kMaxDelay = 2048;      // SM clock cycles of per-instance random delay
static const unsigned kBad = 100;       // result code: timed out, aborted or not written

__device__ __forceinline__ unsigned ld_rlx(const unsigned* p) {
  unsigned v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ void st_rlx(unsigned* p, unsigned v) {
  asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory"); }
__device__ __forceinline__ unsigned ld_weak(const unsigned* p) {
  unsigned v; asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ void st_weak(unsigned* p, unsigned v) {
  asm volatile("st.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory"); }
__device__ __forceinline__ unsigned long long gtime() {
  unsigned long long t; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t)); return t; }
__device__ __forceinline__ unsigned smem_u32(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned rank) {
  unsigned r; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(r) : "r"(a), "r"(rank)); return r; }
__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory"); }

__host__ __device__ __forceinline__ unsigned mix(unsigned h) {
  h ^= h >> 16; h *= 0x7FEB352Du; h ^= h >> 15; h *= 0x846CA68Bu; h ^= h >> 16; return h; }
__host__ __device__ __forceinline__ unsigned delayOf(unsigned seed, unsigned i, unsigned c, unsigned role) {
  return mix(seed ^ (i * 0x9E3779B9u) ^ (c * 0x85EBCA6Bu) ^ (role * 0xC2B2AE35u)) % (kMaxDelay + 1);
}

// Grid: 2*C CTAs in two-CTA clusters, one CTA per SM (forced by 120 KiB of dynamic shared memory).
// Rank 0 is the issuer, rank 1 the observer. In each CTA warp 0 runs the instances (lane 0 does the
// memory operations); in rank 0, warps 1..7 flood the SM's store path with .cg stores of a 1 GiB buffer (T300d).
__global__ void __cluster_dims__(2, 1, 1)
litmus(int issuerFence, int observerFence, int weak, int C, int iters, unsigned* X, const unsigned* src,
       unsigned* R0, unsigned* R1, unsigned* rv0, unsigned* rv1, unsigned* abortw, unsigned* press,
       unsigned pressLines, unsigned seed, unsigned* smid) {
  extern __shared__ unsigned dyn[];
  __shared__ __align__(8) unsigned long long bar;
  __shared__ __align__(16) unsigned dst[4];
  __shared__ volatile int done;
  unsigned rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  const int c = blockIdx.x / 2;
  const unsigned lane = threadIdx.x & 31;
  const unsigned barLocal = smem_u32(&bar);
  if (threadIdx.x == 0) {
    done = 0;
    unsigned s; asm volatile("mov.u32 %0, %%smid;" : "=r"(s)); smid[blockIdx.x] = s;
    if (rank == 1) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(barLocal) : "memory");
    asm volatile("fence.acq_rel.cluster;" ::: "memory");
  }
  __syncthreads();
  cluster_sync();
  if (threadIdx.x < 32) {
    unsigned* mine = (rank ? rv1 : rv0) + (size_t)c * 32;
    const unsigned* other = (rank ? rv0 : rv1) + (size_t)c * 32;
    unsigned* ab = abortw + (size_t)c * 32;
    const unsigned barPeer = mapa(barLocal, 1), dstPeer = mapa(smem_u32(dst), 1);
    for (int i = 0; i < iters; ++i) {
      const size_t rk = (size_t)c * iters + i;
      // the observer opens phase i: its own arrival plus 16 expected bytes
      if (rank == 1 && lane == 0)
        asm volatile("{ .reg .b64 st; mbarrier.arrive.expect_tx.relaxed.cta.shared::cta.b64 st, [%0], 16; }"
                     :: "r"(barLocal) : "memory");
      // two-thread rendezvous, then an independent random delay on each side
      if (lane == 0) st_rlx(mine, i + 1);
      unsigned long long t0 = gtime();
      bool timedOut = false;
      while (ld_rlx(other) < (unsigned)(i + 1)) {
        if (gtime() - t0 > 5000000ull) { timedOut = true; break; }   // 5 ms (T300b, as T129c)
      }
      unsigned stop = (timedOut || ld_rlx(ab) != 0) ? 1u : 0u;
      stop = __shfl_sync(0xffffffffu, stop, 0);
      if (stop) { if (lane == 0) st_rlx(ab, 1); break; }
      long long d = delayOf(seed, i, c, rank), c0 = clock64();
      while (clock64() - c0 < d) { }
      __syncwarp();
      unsigned fail = 0;
      unsigned* x = X + ((size_t)i * C + c) * kLoads * 32;   // fresh 128-byte lines per instance
      if (lane == 0) {
        if (rank == 0) {
          if (weak) {
#pragma unroll
            for (int k = 0; k < kLoads; ++k) st_weak(x + k * 32, 2);
          } else {
#pragma unroll
            for (int k = 0; k < kLoads; ++k) st_rlx(x + k * 32, 2);
          }
          if (issuerFence == 1) asm volatile("fence.acq_rel.cluster;" ::: "memory");
          else if (issuerFence >= 2) {
            const long long spin = issuerFence == 2 ? 1024 : 4096, s0 = clock64();
            while (clock64() - s0 < spin) { }
          }
          asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0], [%1], 16, [%2];"
                       :: "r"(dstPeer), "l"(src), "r"(barPeer) : "memory");
          R0[rk] = 0;
        } else {
          unsigned ok = 0;
          unsigned long long t1 = gtime();
          while (!ok) {
            asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 p, [%1], %2; "
                         "selp.u32 %0, 1, 0, p; }" : "=r"(ok) : "r"(barLocal), "r"((unsigned)(i & 1)) : "memory");
            if (!ok && gtime() - t1 > 5000000ull) break;   // 5 ms (T300b, as T129c)
          }
          if (ok) {
            if (observerFence == F_ACQREL_CL) asm volatile("fence.acq_rel.cluster;" ::: "memory");
            else if (observerFence == F_PROXY) asm volatile("fence.proxy.async;" ::: "memory");
            else if (observerFence == F_PROXY_G) asm volatile("fence.proxy.async.global;" ::: "memory");
            unsigned stale = 0;
            if (weak) {
              for (int k = 0; k < kLoads; ++k) stale += ld_weak(x + k * 32) != 2u;
            } else {
              for (int k = 0; k < kLoads; ++k) stale += ld_rlx(x + k * 32) != 2u;
            }
            R1[rk] = stale;
          } else {
            R1[rk] = kBad; st_rlx(ab, 1); fail = 1;
          }
        }
      }
      fail = __shfl_sync(0xffffffffu, fail, 0);
      if (fail) break;
      __syncwarp();
    }
    if (lane == 0) done = 1;
  } else if (rank == 0) {
    unsigned s = seed ^ (blockIdx.x * 7919u) ^ (threadIdx.x * 104729u);
    while (!done) {
      for (int j = 0; j < 16; ++j) {
        s = s * 1664525u + 1013904223u;
        asm volatile("st.global.cg.u32 [%0], %1;" :: "l"(press + (size_t)(s % pressLines) * 32), "r"(s) : "memory");
      }
    }
  }
  cluster_sync();   // the observer's shared memory outlives every copy into it
}

int main() {
  int dev = 0, sms = 0;
  CHECK(cudaSetDevice(dev));
  cudaDeviceProp prop; CHECK(cudaGetDeviceProperties(&prop, dev));
  CHECK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
  const int C = sms / 2, iters = 2000, threads = 256;
  const int launches = getenv("LAUNCHES") ? atoi(getenv("LAUNCHES")) : 7;
  const int dynSmem = 120 * 1024;            // over half an SM's shared memory: one CTA per SM
  const unsigned pressLines = 1u << 23;      // 1 GiB of 128-byte lines
  CHECK(cudaFuncSetAttribute(litmus, cudaFuncAttributeMaxDynamicSharedMemorySize, dynSmem));
  const size_t inst = (size_t)C * iters, xWords = inst * kLoads * 32;
  unsigned *X, *src, *R0, *R1, *rv0, *rv1, *ab, *press, *dSmid;
  CHECK(cudaMalloc(&X, xWords * 4)); CHECK(cudaMalloc(&src, 64)); CHECK(cudaMemset(src, 0x5a, 64));
  CHECK(cudaMalloc(&R0, inst * 4)); CHECK(cudaMalloc(&R1, inst * 4));
  CHECK(cudaMalloc(&rv0, (size_t)C * 128)); CHECK(cudaMalloc(&rv1, (size_t)C * 128));
  CHECK(cudaMalloc(&ab, (size_t)C * 128));
  CHECK(cudaMalloc(&press, (size_t)pressLines * 128)); CHECK(cudaMemset(press, 0, (size_t)pressLines * 128));
  CHECK(cudaMalloc(&dSmid, 2 * C * 4));
  unsigned* h0 = (unsigned*)malloc(inst * 4); unsigned* h1 = (unsigned*)malloc(inst * 4);
  unsigned* hs = (unsigned*)malloc(2 * C * 4);
  if (!h0 || !h1 || !hs) { printf("host allocation failed\n"); return 1; }
  printf("device %s (cc %d.%d) SMs=%d clusters=%d iters/launch=%d launches/arm=%d stores/instance=%d dynSmem=%d delay<=%d cycles\n",
         prop.name, prop.major, prop.minor, sms, C, iters, launches, (int)kLoads, dynSmem, kMaxDelay);
  for (int a = 0; a < NARM; ++a) {
    unsigned long long valid = 0, bad = 0, missed = 0, instWithMiss = 0, sameSm = 0;
    for (int L = 0; L < launches; ++L) {
      CHECK(cudaMemset(X, 0, xWords * 4));
      CHECK(cudaMemset(R0, 0xff, inst * 4)); CHECK(cudaMemset(R1, 0xff, inst * 4));
      CHECK(cudaMemset(rv0, 0, (size_t)C * 128)); CHECK(cudaMemset(rv1, 0, (size_t)C * 128));
      CHECK(cudaMemset(ab, 0, (size_t)C * 128));
      unsigned seed = 13579u + 977u * L + 31u * a;
      litmus<<<2 * C, threads, dynSmem>>>(kArm[a].issuerFence, kArm[a].observerFence, kArm[a].weak, C, iters, X, src,
                                          R0, R1, rv0, rv1, ab, press, pressLines, seed, dSmid);
      CHECK(cudaGetLastError()); CHECK(cudaDeviceSynchronize());
      CHECK(cudaMemcpy(h0, R0, inst * 4, cudaMemcpyDeviceToHost));
      CHECK(cudaMemcpy(h1, R1, inst * 4, cudaMemcpyDeviceToHost));
      CHECK(cudaMemcpy(hs, dSmid, 2 * C * 4, cudaMemcpyDeviceToHost));
      for (int c = 0; c < C; ++c) sameSm += hs[2 * c] == hs[2 * c + 1];
      for (size_t k = 0; k < inst; ++k) {
        if (h0[k] != 0 || h1[k] > kLoads) { ++bad; continue; }
        ++valid; missed += h1[k]; instWithMiss += h1[k] != 0;
      }
    }
    printf("\n%s\n", kArm[a].name);
    printf("  instances valid: %llu  invalid: %llu  clusters with both CTAs on one SM: %llu\n", valid, bad, sameSm);
    printf("  observer reads missing the issuer's earlier store: %llu of %llu words; instances with any: %llu\n",
           missed, valid * kLoads, instWithMiss);
  }
  return 0;
}
