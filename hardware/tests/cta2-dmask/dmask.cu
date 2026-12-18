// Where the paired tcgen05.mma.cta_group::2 disable-output-lane mask (8 words for ::2, PTX S:44170-44189) sends each bit: which CTA's Tensor-Memory lane loses its D output. One SS M=256 N=128 kind::f16 paired MMA (mode 0 of pair_mma_layout.cu) issued by rank ISSUER, D preset to a sentinel; a lane the mask disables keeps the sentinel, so the bit -> (CTA, lane) map is read directly. One bit set at a time (argv), sweeping representative bits.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cuda_runtime.h>
#include <cuda_fp16.h>

#define NCOLS 512
#define SENT 0xDEADBEEFu
#define SMEM_BYTES 49152
#define DECOY_F16 0x3400u

__device__ __forceinline__ uint32_t off(uint32_t r, uint32_t k, uint32_t lbo, uint32_t sbo) {
  return (r % 8) * 16 + (r / 8) * sbo + (k % 8) * 2 + (k / 8) * lbo;
}
__device__ __forceinline__ uint64_t enc(uint32_t x) { return (uint64_t)((x & 0x3FFFF) >> 4); }
__device__ __forceinline__ uint64_t sdesc(uint32_t addr, uint32_t lbo, uint32_t sbo) {
  return enc(addr) | (enc(lbo) << 16) | (enc(sbo) << 32) | (1ull << 46);
}
__device__ __forceinline__ uint32_t h16(float v) { return (uint32_t)__half_as_ushort(__float2half_rn(v)); }
__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive.release;\n\tbarrier.cluster.wait.acquire;" ::: "memory");
}
// A[r][0]=i, A[r][1]=1 ; B[n][0]=1, B[n][1]=256 n ; so D[r][n] = i + 256 n (integers < 2^24).
__device__ __forceinline__ float aval(uint32_t i, uint32_t k) { return k == 0 ? (float)i : k == 1 ? 1.0f : 0.0f; }
__device__ __forceinline__ float bval(uint32_t j, uint32_t k) { return k == 0 ? 1.0f : k == 1 ? 256.0f * (float)j : 0.0f; }

// mode 0 operands. M defaults to 256; build M=128 (the 2x2 atom) with -DMDIM=128u. ISSUER (default 0) is the rank whose thread 0 issues the MMA and its commit; -DISSUER=1 issues from the odd CTA.
#ifndef MDIM
#define MDIM 256u
#endif
#ifndef ISSUER
#define ISSUER 0u
#endif
#define M MDIM
#define N 128u
#define LBO 128u
#define SBO 256u
#define AOFF 0u
#define BOFF 4096u

__device__ __forceinline__ void mma_ss_mask(uint32_t d, uint64_t da, uint64_t db, uint32_t idesc, const uint32_t* m) {
  // enable-input-d = false (D = A*B), 8-word disable-output-lane vector {m0..m7}
  asm volatile("{ .reg .pred p; setp.ne.b32 p, %12, 0;\n\t"
               "tcgen05.mma.cta_group::2.kind::f16 [%0], %1, %2, %3, {%4,%5,%6,%7,%8,%9,%10,%11}, p; }"
               :: "r"(d), "l"(da), "l"(db), "r"(idesc),
                  "r"(m[0]), "r"(m[1]), "r"(m[2]), "r"(m[3]), "r"(m[4]), "r"(m[5]), "r"(m[6]), "r"(m[7]),
                  "r"(0u) : "memory");
}

__global__ void __cluster_dims__(2, 1, 1) __launch_bounds__(128)
kernel(uint32_t dbit, uint32_t* raw, uint32_t* info) {
  extern __shared__ unsigned char dsm[];
  __shared__ __align__(8) uint64_t bar;
  __shared__ uint32_t tbase;
  const uint32_t tid = threadIdx.x, warp = tid / 32;
  uint32_t rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  const uint32_t s_dsm = (uint32_t)__cvta_generic_to_shared(dsm);
  unsigned char* buf = dsm + ((1024u - (s_dsm & 1023u)) & 1023u);
  cluster_sync();

  if (warp == 0) {
    uint32_t dst = (uint32_t)__cvta_generic_to_shared(&tbase);
    asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(dst), "n"(NCOLS));
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;");
  }
  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;");
  const uint32_t base = tbase;
  if (tid == 0) { info[rank * 8 + 0] = base; }
  const uint32_t quarter = base + ((32u * warp) << 16);

  // preset every D cell to the sentinel; a disabled lane keeps it
  for (uint32_t c0 = 0; c0 < NCOLS; c0 += 8)
    asm volatile("tcgen05.st.sync.aligned.32x32b.x8.b32 [%0], {%1,%1,%1,%1,%1,%1,%1,%1};"
                 :: "r"(quarter + c0), "r"(SENT) : "memory");
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");

  for (uint32_t e = tid; e < SMEM_BYTES / 2; e += 128) ((unsigned short*)buf)[e] = (unsigned short)DECOY_F16;
  __syncthreads();
  const uint32_t Mh = M / 2, Nh = N / 2, K = 16;
  for (uint32_t e = tid; e < Mh * K; e += 128) {       // A, K-major canonical
    uint32_t r = e / K, k = e % K;
    *(unsigned short*)(buf + AOFF + off(r, k, LBO, SBO)) = (unsigned short)h16(aval(rank * Mh + r, k));
  }
  for (uint32_t e = tid; e < Nh * K; e += 128) {       // B, K-major canonical
    uint32_t n = e / K, k = e % K;
    *(unsigned short*)(buf + BOFF + off(n, k, LBO, SBO)) = (unsigned short)h16(bval(rank * Nh + n, k));
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  const uint32_t barA = (uint32_t)__cvta_generic_to_shared(&bar);
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(barA) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  cluster_sync();

  if (rank == ISSUER && tid == 0) {
    asm volatile("tcgen05.fence::after_thread_sync;");
    const uint32_t s = (uint32_t)__cvta_generic_to_shared(buf);
    const uint32_t idesc = (1u << 4) | ((N >> 3) << 17) | ((M >> 4) << 24);
    info[3] = idesc;
    uint32_t m[8] = {0, 0, 0, 0, 0, 0, 0, 0};
    if (dbit < 256) m[dbit >> 5] = 1u << (dbit & 31);
    uint64_t da = sdesc(s + AOFF, LBO, SBO), db = sdesc(s + BOFF, LBO, SBO);
    mma_ss_mask(base, da, db, idesc, m);
    asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;"
                 :: "r"(barA), "h"((unsigned short)3) : "memory");
  }
  __syncwarp();
  uint32_t done = 0, spins = 0;
  while (!done && ++spins < (1u << 24))
    asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
                 : "=r"(done) : "r"(barA), "r"(0u) : "memory");
  if (!done) atomicAdd(&info[rank * 8 + 1], 1u);
  __syncwarp();
  asm volatile("tcgen05.fence::after_thread_sync;");

  for (uint32_t c0 = 0; c0 < NCOLS; c0 += 8) {
    uint32_t r[8];
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x8.b32 {%0,%1,%2,%3,%4,%5,%6,%7}, [%8];"
                 : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7])
                 : "r"(quarter + c0) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
    for (int j = 0; j < 8; ++j) raw[(rank * 128 + tid) * NCOLS + c0 + j] = r[j];
  }

  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  cluster_sync();
  if (warp == 0) {
    asm volatile("tcgen05.fence::after_thread_sync;");
    asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;" :: "r"(base), "n"(NCOLS));
  }
  cluster_sync();
}

#define CK(x) do { cudaError_t e=(x); if(e!=cudaSuccess){printf("CUDA_ERROR %s line %d\n",cudaGetErrorString(e),__LINE__);return 1;} } while(0)

int main(int argc, char** argv) {
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  printf("device %s cc %d.%d\n", prop.name, prop.major, prop.minor);
  if (prop.major < 10) { printf("SKIP requires Blackwell tcgen05\n"); return 0; }
  const uint32_t ROWS = 256;
  uint32_t *raw, *info;
  CK(cudaMallocManaged(&raw, (size_t)ROWS * NCOLS * sizeof(uint32_t)));
  CK(cudaMallocManaged(&info, 16 * sizeof(uint32_t)));
  CK(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, SMEM_BYTES + 1024));
  // bits to sweep: span all 8 words and their boundaries
  int bits[] = {0, 1, 2, 31, 32, 33, 63, 64, 65, 95, 96, 127, 128, 129, 159, 160, 191, 192, 223, 224, 255, 999};
  int nb = (argc > 1) ? 1 : (int)(sizeof(bits) / sizeof(bits[0]));
  if (argc > 1) bits[0] = atoi(argv[1]);
  printf("bit | disabled (rank,lane) all-SENT over D cols 0..%u | #disabled lanes | sanity: #written lanes\n", N - 1);
  for (int bi = 0; bi < nb; ++bi) {
    uint32_t b = (uint32_t)bits[bi];
    for (size_t i = 0; i < (size_t)ROWS * NCOLS; ++i) raw[i] = 0;
    info[0] = info[1] = info[2] = info[3] = 0; info[9] = 0;
    kernel<<<2, 128, SMEM_BYTES + 1024>>>(b, raw, info);
    cudaError_t e = cudaDeviceSynchronize();
    if (e != cudaSuccess) { printf("bit %u: CUDA %s\n", b, cudaGetErrorString(e)); continue; }
    int ndis = 0, nwritten = 0, firstR = -1, firstL = -1;
    for (uint32_t rk = 0; rk < 2; ++rk)
      for (uint32_t L = 0; L < 128; ++L) {
        bool allsent = true, anywritten = false;
        for (uint32_t c = 0; c < N; ++c) {
          uint32_t v = raw[(rk * 128 + L) * NCOLS + c];
          if (v != SENT) { allsent = false; anywritten = true; }
        }
        if (allsent) { ndis++; if (firstR < 0) { firstR = rk; firstL = L; } }
        if (anywritten) nwritten++;
      }
    if (b >= 256)
      printf("b=%-4u (no bit set)   disabled=%d  written=%d%s\n", b, ndis, nwritten,
             ndis == 0 ? "  [control: none disabled]" : "  [UNEXPECTED]");
    else
      printf("b=%-4u -> rank %d lane %3d   disabled=%d  written=%d  (timeouts %u)\n",
             b, firstR, firstL, ndis, nwritten, info[1] + info[9]);
  }
  CK(cudaFree(raw)); CK(cudaFree(info));
  return 0;
}
