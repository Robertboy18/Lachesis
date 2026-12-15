// T1549: litmus/mbarrier/mbarrier-phase0-parity-wait-reads-incomplete-phase1-hides-race.litmus on the B300.
// One CTA of 96 threads per trial group; lane 0 of warps 0, 1, 2 run the litmus threads 0, 32, 64 verbatim (inline PTX);
// the other lanes only meet bar.sync 0. Each CTA runs T trials, each with its own mbarrier word and its own x, f1, f2
// (three separate allocations, one 128-byte line per trial), zeroed before every launch.
// Rows (compile-time, one kernel each):
//   0 Q   the litmus program.
//   1 CA  control: warp 1 does not wait for f1 (the f1 dependency dropped); warp 2 unchanged.
//   2 CB  control: warp 2 drops its release arrive and its wait (st x; st.relaxed f1).
//   3 CC  control: warp 2 drops only its wait (st x; arrive.release; st.relaxed f1), the variant the model calls racy.
//   4 QP  Q with warp 0 first loading x before bar.sync 0 (x's line primed in the CTA's L1), read 0 there.
//   5 CBP CB with the same priming load: a window for a stale L1 line after the same SM's store.
// In every row warp 2 first spins d cycles on %clock64 before its st x, d = 256 * (hash(launch, cta, trial) mod 16),
// to open a window for a stale x where an order is missing. Warp 0 stores the x it read to out[] (rows 4 and 5: plus
// 256 times the priming load's value, which is 0 unless the CTA saw x before its trial began).
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "%s:%d %s: %s\n", __FILE__, __LINE__, #x, cudaGetErrorString(e_)); exit(2); } } while (0)

constexpr int TMAX = 256, STRIDE = 32, NBIN = 16;
__host__ __device__ inline unsigned mix(unsigned a, unsigned b, unsigned c) {
  unsigned h = a * 0x9E3779B1u ^ (b + 0x7F4A7C15u) * 0x85EBCA77u ^ (c + 0x165667B1u) * 0xC2B2AE3Du;
  h ^= h >> 15; h *= 0x2C1B3C6Du; h ^= h >> 12; h *= 0x297A2D39u; h ^= h >> 15; return h;
}

template <int ROW>
__global__ void __launch_bounds__(96) k(unsigned *X, unsigned *F1, unsigned *F2, unsigned *out, int T, unsigned launch) {
  __shared__ __align__(8) unsigned long long mb[TMAX];
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
#pragma unroll 1
  for (int t = 0; t < T; t++) {
    const size_t i = (size_t)blockIdx.x * T + t;
    const unsigned long long x = (unsigned long long)__cvta_generic_to_global(X + i * STRIDE);
    const unsigned long long f1 = (unsigned long long)__cvta_generic_to_global(F1 + i * STRIDE);
    const unsigned long long f2 = (unsigned long long)__cvta_generic_to_global(F2 + i * STRIDE);
    const unsigned m = (unsigned)__cvta_generic_to_shared(&mb[t]);
    if (tid == 0) {
      asm volatile("{\n\t.reg .pred p1;\n\t"
                   "mbarrier.init.shared::cta.b64 [%0], 3;\n\t"
                   "mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0], 3;\n\t"
                   "mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 p1, [%0], 0;\n\t}"
                   :: "r"(m) : "memory");
    }
    unsigned rp = 0;
    if (ROW >= 4 && tid == 0) asm volatile("ld.global.u32 %0, [%1];" : "=r"(rp) : "l"(x) : "memory");
    asm volatile("bar.sync 0;" ::: "memory");
    if (lane == 0) {
      if (warp == 0) {
        unsigned r2;
        asm volatile("{\n\t.reg .u32 r0;\n\t.reg .pred p0, p4;\n"
                     "LF0_%=:\n\tld.acquire.cta.global.u32 r0, [%1];\n\tsetp.ne.u32 p0, r0, 0;\n\t@!p0 bra LF0_%=;\n"
                     "LP0_%=:\n\tmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p4, [%2], 0;\n\t@!p4 bra LP0_%=;\n\t"
                     "ld.global.u32 %0, [%3];\n\t}"
                     : "=r"(r2) : "l"(f2), "r"(m), "l"(x) : "memory");
        out[i] = r2 | (rp << 8);
      } else if (warp == 1) {
        if (ROW != 1) {   // rows 0, 2, 3, 4, 5
          asm volatile("{\n\t.reg .u32 r1;\n\t.reg .pred p6;\n"
                       "LF1_%=:\n\tld.relaxed.cta.global.u32 r1, [%0];\n\tsetp.ne.u32 p6, r1, 0;\n\t@!p6 bra LF1_%=;\n\t"
                       "mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%1];\n\t"
                       "st.release.cta.global.u32 [%2], 1;\n\t}"
                       :: "l"(f1), "r"(m), "l"(f2) : "memory");
        } else {
          asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0];\n\t"
                       "st.release.cta.global.u32 [%1], 1;"
                       :: "r"(m), "l"(f2) : "memory");
        }
      } else {
        const unsigned long long d = 256ull * (mix(launch, blockIdx.x, t) % NBIN);
        if (ROW == 0 || ROW == 1 || ROW == 4) {
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .pred pd, p3;\n\t"
                       "mov.u64 c0, %%clock64;\n"
                       "DL_%=:\n\tmov.u64 c1, %%clock64;\n\tsub.u64 dc, c1, c0;\n\tsetp.lt.u64 pd, dc, %3;\n\t@pd bra DL_%=;\n\t"
                       "st.global.u32 [%0], 1;\n\t"
                       "mbarrier.arrive.release.cta.shared::cta.b64 _, [%1];\n"
                       "LP2B_%=:\n\tmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p3, [%1], 0;\n\t@!p3 bra LP2B_%=;\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d) : "memory");
        } else if (ROW == 2 || ROW == 5) {
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .pred pd;\n\t"
                       "mov.u64 c0, %%clock64;\n"
                       "DL_%=:\n\tmov.u64 c1, %%clock64;\n\tsub.u64 dc, c1, c0;\n\tsetp.lt.u64 pd, dc, %2;\n\t@pd bra DL_%=;\n\t"
                       "st.global.u32 [%0], 1;\n\t"
                       "st.relaxed.cta.global.u32 [%1], 1;\n\t}"
                       :: "l"(x), "l"(f1), "l"(d) : "memory");
        } else {
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .pred pd;\n\t"
                       "mov.u64 c0, %%clock64;\n"
                       "DL_%=:\n\tmov.u64 c1, %%clock64;\n\tsub.u64 dc, c1, c0;\n\tsetp.lt.u64 pd, dc, %3;\n\t@pd bra DL_%=;\n\t"
                       "st.global.u32 [%0], 1;\n\t"
                       "mbarrier.arrive.release.cta.shared::cta.b64 _, [%1];\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d) : "memory");
        }
      }
    }
  }
}

typedef void (*KF)(unsigned *, unsigned *, unsigned *, unsigned *, int, unsigned);
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: test <label> <launches per row>\n"); return 2; }
  const char *label = argv[1]; const int launches = atoi(argv[2]);
  const int nblk = 1184, T = TMAX; const size_t n = (size_t)nblk * T;
  constexpr int NR = 6;
  KF kf[NR] = {k<0>, k<1>, k<2>, k<3>, k<4>, k<5>};
  const char *rn[NR] = {"Q  litmus", "CA no f1 dependency", "CB warp 2 no arrive, no wait", "CC warp 2 no wait",
                        "QP litmus, x primed", "CBP CB, x primed"};
  for (int r = 0; r < NR; r++) { cudaFuncAttributes a; CK(cudaFuncGetAttributes(&a, kf[r])); }   // load every kernel first
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0)); int drv; CK(cudaDriverGetVersion(&drv));
  printf("T1549 %s device=%s sms=%d driver=%d grid=%dx96 trials/CTA=%d launches/row=%d trials/row=%zu\n",
         label, p.name, p.multiProcessorCount, drv, nblk, T, launches, n * launches);
  unsigned *X, *F1, *F2, *out;
  CK(cudaMalloc(&X, n * STRIDE * 4)); CK(cudaMalloc(&F1, n * STRIDE * 4)); CK(cudaMalloc(&F2, n * STRIDE * 4)); CK(cudaMalloc(&out, n * 4));
  std::vector<unsigned> h(n);
  unsigned long long stale[NR][NBIN] = {}, fresh[NR][NBIN] = {}, other[NR] = {};
  for (int L = 0; L < launches; L++)
    for (int r = 0; r < NR; r++) {
      const unsigned launch = (unsigned)(L * NR + r);
      CK(cudaMemset(X, 0, n * STRIDE * 4)); CK(cudaMemset(F1, 0, n * STRIDE * 4)); CK(cudaMemset(F2, 0, n * STRIDE * 4));
      CK(cudaMemset(out, 0xFF, n * 4));
      kf[r]<<<nblk, 96>>>(X, F1, F2, out, T, launch);
      CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
      CK(cudaMemcpy(h.data(), out, n * 4, cudaMemcpyDeviceToHost));
      for (int b = 0; b < nblk; b++)
        for (int t = 0; t < T; t++) {
          const unsigned v = h[(size_t)b * T + t], bin = mix(launch, b, t) % NBIN;
          if (v == 0) stale[r][bin]++; else if (v == 1) fresh[r][bin]++; else other[r]++;
        }
    }
  for (int r = 0; r < NR; r++) {
    unsigned long long s = 0, f = 0;
    for (int b = 0; b < NBIN; b++) { s += stale[r][b]; f += fresh[r][b]; }
    printf("row %-30s trials=%llu x0(stale)=%llu x1=%llu other=%llu\n", rn[r], s + f + other[r], s, f, other[r]);
    printf("    stale by warp-2 delay (cycles):");
    for (int b = 0; b < NBIN; b++) printf(" %d:%llu/%llu", b * 256, stale[r][b], stale[r][b] + fresh[r][b]);
    printf("\n");
  }
  return 0;
}
