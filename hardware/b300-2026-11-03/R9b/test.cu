// R9b: R9's question (may a bulk store be performed before its issuer's earlier load returns?) on T129c's harness, which
// shows load buffering through a remote arrive and a bulk copy's completion. Arms BULK and BULK_DEP are new: the issuer's
// eight loads are followed by a 16-byte cp.async.bulk shared->global store of a nonzero tag into a fresh line, which the
// observer polls (ld.acquire.gpu) before storing to the loaded lines. Arm STORE writes the tag with a plain relaxed store
// instead, as a comparator on the same observer path. Arms 0-2 repeat T129c.
// From T129c: its two waits are bounded at 5 ms and there is no abort: an instance whose rendezvous or
// observer wait timed out (and every later instance of that cluster in the launch) is counted invalid, and each
// launch reports which side timed out first and at which iteration.
// lb-through-bulk-complete-tx: can a thread's global loads return a cluster peer's stores that the
// peer made only after observing (acquire.cluster) the complete_tx of a bulk copy the thread issued
// after those loads? PTX says the copy's complete_tx "does not transitively establish ordering with
// respect to prior instructions from the issuing thread" (S:7240-7244), so it allows this load
// buffering; a model that performs an operation's events only after its issuer's earlier accesses
// forbids it. T116/T118's shape (L769, L792), with the remote arrive replaced by a bulk copy.
// Build: nvcc -O3 -arch=sm_103a test.cu -o test
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cuda_runtime.h>

#define CHECK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { \
  printf("CUDA error %s at line %d\n", cudaGetErrorString(e_), __LINE__); return 1; } } while (0)

enum { A_COPY = 0, A_COPY_DEP = 1, A_ARRIVE = 2, A_BULK = 3, A_BULK_DEP = 4, A_STORE = 5, NARM = 6 };
static const char* kName[NARM] = {
  "COPY (question): 8 ld.relaxed.gpu; cp.async.bulk 16 B to peer smem, complete_tx on peer barrier",
  "COPY_DEP (negative control): as COPY, but the copy's source address depends on the loaded values",
  "ARRIVE (positive control, T116/T118): 8 ld.relaxed.gpu; mbarrier.arrive.relaxed.cluster on peer barrier",
  "BULK (R9): 8 ld.relaxed.gpu; cp.async.bulk 16 B shared->global to a fresh line; observer polls that line",
  "BULK_DEP (negative control): as BULK, but the bulk store's global address depends on the loaded values",
  "STORE (comparator): as BULK, but the tag is a plain st.relaxed.gpu to the fresh line, same observer"};
enum { kLoads = 8 };
static const int kMaxDelay = 2048;      // SM clock cycles of per-instance random delay
static const unsigned kBad = 100;       // result code: timed out, aborted or not written

__device__ __forceinline__ unsigned ld_rlx(const unsigned* p) {
  unsigned v; asm volatile("ld.relaxed.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(p) : "memory"); return v; }
__device__ __forceinline__ void st_rlx(unsigned* p, unsigned v) {
  asm volatile("st.relaxed.gpu.global.u32 [%0], %1;" :: "l"(p), "r"(v) : "memory"); }
__device__ __forceinline__ unsigned ld_cg(const unsigned* p) {
  unsigned v; asm volatile("ld.global.cg.u32 %0, [%1];" : "=r"(v) : "l"(p)); return v; }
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
// memory operations); in rank 0, warps 1..7 keep the SM's load path full with .cg loads of a 1 GiB
// buffer, as in T116, so the issuer's loads stay queued.
__global__ void __cluster_dims__(2, 1, 1)
litmus(int arm, int C, int iters, unsigned* X, const unsigned* src, unsigned* R0, unsigned* R1,
       unsigned* rv0, unsigned* rv1, unsigned* abortw, const unsigned* press, unsigned pressLines, unsigned* Y,
       unsigned seed, unsigned* smid) {
  extern __shared__ unsigned dyn[];
  __shared__ __align__(8) unsigned long long bar;
  __shared__ __align__(16) unsigned dst[4];
  __shared__ __align__(16) unsigned tagsrc[4];   // source of the bulk stores: a nonzero tag
  __shared__ volatile int done;
  unsigned rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  const int c = blockIdx.x / 2;
  const unsigned lane = threadIdx.x & 31;
  const unsigned barLocal = smem_u32(&bar);
  if (threadIdx.x == 0) {
    done = 0;
    unsigned s; asm volatile("mov.u32 %0, %%smid;" : "=r"(s)); smid[blockIdx.x] = s;
    if (rank == 1) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(barLocal) : "memory");
    tagsrc[0] = tagsrc[1] = tagsrc[2] = tagsrc[3] = 0xA5A5A5A5u;
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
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
      // the observer opens phase i: its own arrival plus 16 expected bytes (copy arms only)
      if (rank == 1 && (arm == A_COPY || arm == A_COPY_DEP) && lane == 0)
        asm volatile("{ .reg .b64 st; mbarrier.arrive.expect_tx.relaxed.cta.shared::cta.b64 st, [%0], 16; }"
                     :: "r"(barLocal) : "memory");
      // two-thread rendezvous, then an independent random delay on each side
      if (rank == 0 && (arm == A_BULK || arm == A_BULK_DEP) && lane == 0) asm volatile("cp.async.bulk.wait_group.read 0;" ::: "memory");   // the previous bulk store has read its source
      if (lane == 0) st_rlx(mine, i + 1);
      unsigned long long t0 = gtime();
      bool timedOut = false;
      while (ld_rlx(other) < (unsigned)(i + 1)) {
        if (gtime() - t0 > 5000000ull) { timedOut = true; break; }   // 5 ms
      }
      unsigned stop = (timedOut || ld_rlx(ab) != 0) ? 1u : 0u;
      stop = __shfl_sync(0xffffffffu, stop, 0);
      if (stop) { if (lane == 0 && timedOut && ld_rlx(ab) == 0) st_rlx(ab, 0x10u | rank | ((unsigned)i << 8)); break; }
      long long d = delayOf(seed, i, c, rank), c0 = clock64();
      while (clock64() - c0 < d) { }
      __syncwarp();
      unsigned fail = 0;
      unsigned* x = X + ((size_t)i * C + c) * kLoads * 32;   // fresh 128-byte lines per instance
      if (lane == 0) {
        if (rank == 0) {
          unsigned r[kLoads];
#pragma unroll
          for (int k = 0; k < kLoads; ++k) r[k] = ld_rlx(x + k * 32);
          if (arm == A_ARRIVE) {
            asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(barPeer) : "memory");
          } else if (arm == A_STORE) {
            st_rlx(Y + rk * 32, 0xA5A5A5A5u);
          } else if (arm >= A_BULK) {
            unsigned* yd = Y + rk * 32;
            if (arm == A_BULK_DEP) {
              unsigned sum = 0;
#pragma unroll
              for (int k = 0; k < kLoads; ++k) sum += r[k];
              yd += (sum == 0x7fffffffu ? 4 : 0);   // never true; makes the address wait for the loads
            }
            asm volatile("cp.async.bulk.global.shared::cta.bulk_group [%0], [%1], 16;" :: "l"(yd), "r"(smem_u32(tagsrc)) : "memory");
            asm volatile("cp.async.bulk.commit_group;" ::: "memory");
          } else {
            const unsigned* s = src;
            if (arm == A_COPY_DEP) {
              unsigned sum = 0;
#pragma unroll
              for (int k = 0; k < kLoads; ++k) sum += r[k];
              s = src + (sum == 0x7fffffffu ? 4 : 0);   // never true; makes the address wait for the loads
            }
            asm volatile("cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%0], [%1], 16, [%2];"
                         :: "r"(dstPeer), "l"(s), "r"(barPeer) : "memory");
          }
          unsigned ones = 0;
#pragma unroll
          for (int k = 0; k < kLoads; ++k) ones += r[k] != 0;
          R0[rk] = ones;
        } else {
          // wait for phase i (acquire, cluster scope), or in the bulk arms for the bulk-stored line, then overwrite
          // the issuer's lines in reverse
          unsigned ok = 0;
          unsigned long long t1 = gtime();
          if (arm >= A_BULK) {
            const unsigned* y = Y + rk * 32;
            while (!ok) {
              unsigned v; asm volatile("ld.acquire.gpu.global.u32 %0, [%1];" : "=r"(v) : "l"(y) : "memory");
              ok = v != 0;
              if (!ok && gtime() - t1 > 5000000ull) break;   // 5 ms
            }
          }
          while (!ok && arm < A_BULK) {
            asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.acquire.cluster.shared::cta.b64 p, [%1], %2; "
                         "selp.u32 %0, 1, 0, p; }" : "=r"(ok) : "r"(barLocal), "r"((unsigned)(i & 1)) : "memory");
            if (!ok && gtime() - t1 > 5000000ull) break;   // 5 ms
          }
          if (ok) {
            for (int k = kLoads - 1; k >= 0; --k) st_rlx(x + k * 32, 1);
            R1[rk] = 0;
          } else {
            R1[rk] = kBad; if (ld_rlx(ab) == 0) st_rlx(ab, 0x20u | ((unsigned)i << 8)); fail = 1;
          }
        }
      }
      fail = __shfl_sync(0xffffffffu, fail, 0);
      if (fail) break;
      __syncwarp();
    }
    if (rank == 0 && (arm == A_BULK || arm == A_BULK_DEP) && lane == 0) asm volatile("cp.async.bulk.wait_group 0;" ::: "memory");
    if (lane == 0) done = 1;
  } else if (rank == 0) {
    unsigned s = seed ^ (blockIdx.x * 7919u) ^ (threadIdx.x * 104729u), acc = 0;
    while (!done) {
      for (int j = 0; j < 16; ++j) {
        s = s * 1664525u + 1013904223u;
        acc += ld_cg(press + (size_t)(s % pressLines) * 32);
      }
    }
    if (acc == 0xdeadbeef) dyn[0] = acc;   // keep the loads live
  }
  cluster_sync();   // the observer's shared memory outlives every copy into it
}

int main() {
  int dev = 0, sms = 0;
  CHECK(cudaSetDevice(dev));
  CHECK(cudaDeviceGetAttribute(&sms, cudaDevAttrMultiProcessorCount, dev));
  const int C = sms / 2, iters = 2000, launches = 20, threads = 256;
  const int dynSmem = 120 * 1024;            // over half an SM's shared memory: one CTA per SM
  const unsigned pressLines = 1u << 23;      // 1 GiB of 128-byte lines
  CHECK(cudaFuncSetAttribute(litmus, cudaFuncAttributeMaxDynamicSharedMemorySize, dynSmem));
  const size_t inst = (size_t)C * iters, xWords = inst * kLoads * 32;
  unsigned *X, *src, *R0, *R1, *rv0, *rv1, *ab, *press, *dSmid;
  CHECK(cudaMalloc(&X, xWords * 4)); CHECK(cudaMalloc(&src, 64)); CHECK(cudaMemset(src, 0x5a, 64));
  unsigned* Y; CHECK(cudaMalloc(&Y, inst * 128));   // one 128-byte line per instance for the bulk stores
  CHECK(cudaMalloc(&R0, inst * 4)); CHECK(cudaMalloc(&R1, inst * 4));
  CHECK(cudaMalloc(&rv0, (size_t)C * 128)); CHECK(cudaMalloc(&rv1, (size_t)C * 128));
  CHECK(cudaMalloc(&ab, (size_t)C * 128));
  CHECK(cudaMalloc(&press, (size_t)pressLines * 128)); CHECK(cudaMemset(press, 0, (size_t)pressLines * 128));
  CHECK(cudaMalloc(&dSmid, 2 * C * 4));
  unsigned* h0 = (unsigned*)malloc(inst * 4); unsigned* h1 = (unsigned*)malloc(inst * 4);
  unsigned* hs = (unsigned*)malloc(2 * C * 4);
  if (!h0 || !h1 || !hs) { printf("host allocation failed\n"); return 1; }
  printf("device SMs=%d clusters=%d iters/launch=%d launches/arm=%d loads/instance=%d dynSmem=%d delay<=%d cycles\n",
         sms, C, iters, launches, (int)kLoads, dynSmem, kMaxDelay);
  const int order[NARM] = {A_BULK, A_STORE, A_BULK_DEP, A_ARRIVE, A_COPY, A_COPY_DEP};
  setvbuf(stdout, nullptr, _IOLBF, 0);
  for (int oi = 0; oi < NARM; ++oi) {
    const int a = order[oi];
    unsigned long long valid = 0, bad = 0, ones = 0, instWithOne = 0, sameSm = 0;
    for (int L = 0; L < launches; ++L) {
      CHECK(cudaMemset(X, 0, xWords * 4)); CHECK(cudaMemset(Y, 0, inst * 128));
      CHECK(cudaMemset(R0, 0xff, inst * 4)); CHECK(cudaMemset(R1, 0xff, inst * 4));
      CHECK(cudaMemset(rv0, 0, (size_t)C * 128)); CHECK(cudaMemset(rv1, 0, (size_t)C * 128));
      CHECK(cudaMemset(ab, 0, (size_t)C * 128));
      unsigned seed = 13579u + 977u * L + 31u * a;
      litmus<<<2 * C, threads, dynSmem>>>(a, C, iters, X, src, R0, R1, rv0, rv1, ab, press, pressLines, Y,
                                          seed, dSmid);
      CHECK(cudaGetLastError()); CHECK(cudaDeviceSynchronize());
      CHECK(cudaMemcpy(h0, R0, inst * 4, cudaMemcpyDeviceToHost));
      CHECK(cudaMemcpy(h1, R1, inst * 4, cudaMemcpyDeviceToHost));
      CHECK(cudaMemcpy(hs, dSmid, 2 * C * 4, cudaMemcpyDeviceToHost));
      for (int c = 0; c < C; ++c) sameSm += hs[2 * c] == hs[2 * c + 1];
      for (size_t k = 0; k < inst; ++k) {
        if (h0[k] > kLoads || h1[k] != 0) { ++bad; continue; }
        ++valid; ones += h0[k]; instWithOne += h0[k] != 0;
      }
      { unsigned* hab = (unsigned*)malloc((size_t)C * 128); CHECK(cudaMemcpy(hab, ab, (size_t)C * 128, cudaMemcpyDeviceToHost));
        int nr0 = 0, nr1 = 0, nw = 0, first = 1 << 30; for (int c = 0; c < C; ++c) { unsigned v = hab[c * 32]; if (!v) continue;
          if ((v & 0x30) == 0x10) { if (v & 1) nr1++; else nr0++; } else if ((v & 0x30) == 0x20) nw++; if ((int)(v >> 8) < first) first = (int)(v >> 8); }
        printf("  arm %d launch %d: bad %llu; clusters failed by rendezvous timeout seen by rank 0: %d, rank 1: %d; by observer wait timeout: %d; earliest failing iteration %d\n", a, L, bad, nr0, nr1, nw, first == (1 << 30) ? -1 : first);
        free(hab); }
    }
    printf("\n%s\n", kName[a]);
    printf("  instances valid: %llu  invalid: %llu  clusters with both CTAs on one SM: %llu\n",
           valid, bad, sameSm);
    printf("  issuer loads returning the observer's later store: %llu of %llu words; instances with any: %llu\n",
           ones, valid * kLoads, instWithOne);
  }
  return 0;
}
