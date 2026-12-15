// T1551: which phase-1 arrive the barrier word takes first in
// litmus/mbarrier/mbarrier-phase0-parity-wait-reads-incomplete-phase1-hides-race.litmus, on the B300.
// T1549's harness (one CTA of 96 threads per trial group; lane 0 of warps 0, 1, 2 run the litmus threads 0, 32, 64 in
// inline PTX; the other lanes only meet bar.sync 0; each CTA runs T trials, each with its own mbarrier word and its own
// x, f1, f2, one 128-byte line per trial in three allocations, zeroed before every launch). One arrive per row is made
// mbarrier.arrive.noComplete.release.cta (S:29444), the only arrive whose state mbarrier.pending_count reads: "the
// pending count of the mbarrier object prior to the arrive-on operation" (S:30162-30174). Phase 1 expects 3 arrivals and
// gets 2, so no arrive completes it (S:29471). The count is stored after the arriving thread's next store.
// Rows (compile-time, one kernel each):
//   0 Q    T1549's row Q, unchanged (no count).
//   1 QA   Q, warp 1's arrive instrumented: 3 = warp 1 first, 2 = warp 2 first.
//   2 QB   Q, warp 2's arrive instrumented: 3 = warp 2 first, 2 = warp 1 first.
//   3 CCA  QA without warp 2's wait (st x; arrive.release; st.relaxed f1).
//   4 CCB  QB without warp 2's wait.
//   5 CALA calibration: warp 2 stores x and f1, spins d2 cycles, then arrives (no wait); warp 1 instrumented as in QA.
//   6 CALB the same, warp 2's arrive instrumented as in QB.
// In every row warp 2 first spins d cycles on %clock64 before its st x, d = 256 * (hash(launch, cta, trial) mod 16), as in
// T1549; in CALA and CALB its arrive follows a second spin of d2 = 256 * ((hash >> 4) mod 16) cycles after its st f1.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { fprintf(stderr, "%s:%d %s: %s\n", __FILE__, __LINE__, #x, cudaGetErrorString(e_)); exit(2); } } while (0)

constexpr int TMAX = 256, STRIDE = 32, NBIN = 16, NR = 7;
__host__ __device__ inline unsigned mix(unsigned a, unsigned b, unsigned c) {
  unsigned h = a * 0x9E3779B1u ^ (b + 0x7F4A7C15u) * 0x85EBCA77u ^ (c + 0x165667B1u) * 0xC2B2AE3Du;
  h ^= h >> 15; h *= 0x2C1B3C6Du; h ^= h >> 12; h *= 0x297A2D39u; h ^= h >> 15; return h;
}
// The spin before warp 2's first store, as T1549's.
#define SPIN(D) "mov.u64 c0, %%clock64;\n" "DL_%=:\n\tmov.u64 c1, %%clock64;\n\tsub.u64 dc, c1, c0;\n\tsetp.lt.u64 pd, dc, " D ";\n\t@pd bra DL_%=;\n\t"
#define SPIN2(D) "mov.u64 c0, %%clock64;\n" "DM_%=:\n\tmov.u64 c1, %%clock64;\n\tsub.u64 dc, c1, c0;\n\tsetp.lt.u64 pd, dc, " D ";\n\t@pd bra DM_%=;\n\t"

template <int ROW>
__global__ void __launch_bounds__(96) k(unsigned *X, unsigned *F1, unsigned *F2, unsigned *out, unsigned *PC, int T, unsigned launch) {
  __shared__ __align__(8) unsigned long long mb[TMAX];
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
#pragma unroll 1
  for (int t = 0; t < T; t++) {
    const size_t i = (size_t)blockIdx.x * T + t;
    const unsigned long long x = (unsigned long long)__cvta_generic_to_global(X + i * STRIDE);
    const unsigned long long f1 = (unsigned long long)__cvta_generic_to_global(F1 + i * STRIDE);
    const unsigned long long f2 = (unsigned long long)__cvta_generic_to_global(F2 + i * STRIDE);
    const unsigned long long pc = (unsigned long long)__cvta_generic_to_global(PC + i);
    const unsigned m = (unsigned)__cvta_generic_to_shared(&mb[t]);
    if (tid == 0) {
      asm volatile("{\n\t.reg .pred p1;\n\t"
                   "mbarrier.init.shared::cta.b64 [%0], 3;\n\t"
                   "mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0], 3;\n\t"
                   "mbarrier.test_wait.parity.relaxed.cta.shared::cta.b64 p1, [%0], 0;\n\t}"
                   :: "r"(m) : "memory");
    }
    asm volatile("bar.sync 0;" ::: "memory");
    if (lane == 0) {
      if (warp == 0) {
        unsigned r2;
        asm volatile("{\n\t.reg .u32 r0;\n\t.reg .pred p0, p4;\n"
                     "LF0_%=:\n\tld.acquire.cta.global.u32 r0, [%1];\n\tsetp.ne.u32 p0, r0, 0;\n\t@!p0 bra LF0_%=;\n"
                     "LP0_%=:\n\tmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p4, [%2], 0;\n\t@!p4 bra LP0_%=;\n\t"
                     "ld.global.u32 %0, [%3];\n\t}"
                     : "=r"(r2) : "l"(f2), "r"(m), "l"(x) : "memory");
        out[i] = r2;
      } else if (warp == 1) {
        if (ROW == 1 || ROW == 3 || ROW == 5) {   // QA, CCA, CALA: warp 1's arrive instrumented
          asm volatile("{\n\t.reg .u32 r1, c;\n\t.reg .b64 s;\n\t.reg .pred p6;\n"
                       "LF1_%=:\n\tld.relaxed.cta.global.u32 r1, [%0];\n\tsetp.ne.u32 p6, r1, 0;\n\t@!p6 bra LF1_%=;\n\t"
                       "mbarrier.arrive.noComplete.release.cta.shared::cta.b64 s, [%1], 1;\n\t"
                       "st.release.cta.global.u32 [%2], 1;\n\t"
                       "mbarrier.pending_count.b64 c, s;\n\t"
                       "st.global.u32 [%3], c;\n\t}"
                       :: "l"(f1), "r"(m), "l"(f2), "l"(pc) : "memory");
        } else {                                  // Q, QB, CCB, CALB: T1549's warp 1
          asm volatile("{\n\t.reg .u32 r1;\n\t.reg .pred p6;\n"
                       "LF1_%=:\n\tld.relaxed.cta.global.u32 r1, [%0];\n\tsetp.ne.u32 p6, r1, 0;\n\t@!p6 bra LF1_%=;\n\t"
                       "mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%1];\n\t"
                       "st.release.cta.global.u32 [%2], 1;\n\t}"
                       :: "l"(f1), "r"(m), "l"(f2) : "memory");
        }
      } else {
        const unsigned h = mix(launch, blockIdx.x, t);
        const unsigned long long d = 256ull * (h % NBIN), d2 = 256ull * ((h >> 4) % NBIN);
        if (ROW == 0 || ROW == 1) {               // Q, QA: T1549's warp 2
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .pred pd, p3;\n\t" SPIN("%3")
                       "st.global.u32 [%0], 1;\n\t"
                       "mbarrier.arrive.release.cta.shared::cta.b64 _, [%1];\n"
                       "LP2B_%=:\n\tmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p3, [%1], 0;\n\t@!p3 bra LP2B_%=;\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d) : "memory");
        } else if (ROW == 2) {                    // QB: warp 2's arrive instrumented
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .b64 s;\n\t.reg .u32 c;\n\t.reg .pred pd, p3;\n\t" SPIN("%3")
                       "st.global.u32 [%0], 1;\n\t"
                       "mbarrier.arrive.noComplete.release.cta.shared::cta.b64 s, [%1], 1;\n"
                       "LP2B_%=:\n\tmbarrier.try_wait.parity.acquire.cta.shared::cta.b64 p3, [%1], 0;\n\t@!p3 bra LP2B_%=;\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t"
                       "mbarrier.pending_count.b64 c, s;\n\t"
                       "st.global.u32 [%4], c;\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d), "l"(pc) : "memory");
        } else if (ROW == 3) {                    // CCA: no wait
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .pred pd;\n\t" SPIN("%3")
                       "st.global.u32 [%0], 1;\n\t"
                       "mbarrier.arrive.release.cta.shared::cta.b64 _, [%1];\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d) : "memory");
        } else if (ROW == 4) {                    // CCB: no wait, warp 2's arrive instrumented
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .b64 s;\n\t.reg .u32 c;\n\t.reg .pred pd;\n\t" SPIN("%3")
                       "st.global.u32 [%0], 1;\n\t"
                       "mbarrier.arrive.noComplete.release.cta.shared::cta.b64 s, [%1], 1;\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t"
                       "mbarrier.pending_count.b64 c, s;\n\t"
                       "st.global.u32 [%4], c;\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d), "l"(pc) : "memory");
        } else if (ROW == 5) {                    // CALA: arrive after f1 and a second spin
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .pred pd;\n\t" SPIN("%3")
                       "st.global.u32 [%0], 1;\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t" SPIN2("%4")
                       "mbarrier.arrive.release.cta.shared::cta.b64 _, [%1];\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d), "l"(d2) : "memory");
        } else {                                  // CALB: the same, warp 2's arrive instrumented
          asm volatile("{\n\t.reg .u64 c0, c1, dc;\n\t.reg .b64 s;\n\t.reg .u32 c;\n\t.reg .pred pd;\n\t" SPIN("%3")
                       "st.global.u32 [%0], 1;\n\t"
                       "st.relaxed.cta.global.u32 [%2], 1;\n\t" SPIN2("%4")
                       "mbarrier.arrive.noComplete.release.cta.shared::cta.b64 s, [%1], 1;\n\t"
                       "mbarrier.pending_count.b64 c, s;\n\t"
                       "st.global.u32 [%5], c;\n\t}"
                       :: "l"(x), "r"(m), "l"(f1), "l"(d), "l"(d2), "l"(pc) : "memory");
        }
      }
    }
  }
}

typedef void (*KF)(unsigned *, unsigned *, unsigned *, unsigned *, unsigned *, int, unsigned);
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: test <label> <launches per row>\n"); return 2; }
  const char *label = argv[1]; const int launches = atoi(argv[2]);
  const int nblk = 1184, T = TMAX; const size_t n = (size_t)nblk * T;
  KF kf[NR] = {k<0>, k<1>, k<2>, k<3>, k<4>, k<5>, k<6>};
  const char *rn[NR] = {"Q    litmus", "QA   warp 1 counted", "QB   warp 2 counted", "CCA  QA, warp 2 no wait",
                        "CCB  QB, warp 2 no wait", "CALA arrive after f1+d2, warp 1 counted", "CALB arrive after f1+d2, warp 2 counted"};
  // The pending count that means warp 1's arrive came first: 3 where warp 1's arrive is counted, 2 where warp 2's is.
  const unsigned w1v[NR] = {0, 3, 2, 3, 2, 3, 2};
  for (int r = 0; r < NR; r++) { cudaFuncAttributes a; CK(cudaFuncGetAttributes(&a, kf[r])); }   // load every kernel first
  cudaDeviceProp p; CK(cudaGetDeviceProperties(&p, 0)); int drv; CK(cudaDriverGetVersion(&drv));
  printf("T1551 %s device=%s sms=%d driver=%d grid=%dx96 trials/CTA=%d launches/row=%d trials/row=%zu\n",
         label, p.name, p.multiProcessorCount, drv, nblk, T, launches, n * launches);
  unsigned *X, *F1, *F2, *out, *PC;
  CK(cudaMalloc(&X, n * STRIDE * 4)); CK(cudaMalloc(&F1, n * STRIDE * 4)); CK(cudaMalloc(&F2, n * STRIDE * 4));
  CK(cudaMalloc(&out, n * 4)); CK(cudaMalloc(&PC, n * 4));
  std::vector<unsigned> h(n), hc(n);
  unsigned long long xs[NR][3] = {}, pcs[NR][6] = {}, joint[NR][2][2] = {}, w1b[NR][NBIN] = {}, totb[NR][NBIN] = {};
  for (int L = 0; L < launches; L++)
    for (int r = 0; r < NR; r++) {
      const unsigned launch = (unsigned)(L * NR + r);
      CK(cudaMemset(X, 0, n * STRIDE * 4)); CK(cudaMemset(F1, 0, n * STRIDE * 4)); CK(cudaMemset(F2, 0, n * STRIDE * 4));
      CK(cudaMemset(out, 0xFF, n * 4)); CK(cudaMemset(PC, 0xFF, n * 4));
      kf[r]<<<nblk, 96>>>(X, F1, F2, out, PC, T, launch);
      CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
      CK(cudaMemcpy(h.data(), out, n * 4, cudaMemcpyDeviceToHost)); CK(cudaMemcpy(hc.data(), PC, n * 4, cudaMemcpyDeviceToHost));
      for (int b = 0; b < nblk; b++)
        for (int t = 0; t < T; t++) {
          const size_t i = (size_t)b * T + t;
          const unsigned v = h[i], c = hc[i], hh = mix(launch, b, t), bin = r >= 5 ? (hh >> 4) % NBIN : hh % NBIN;
          xs[r][v == 0 ? 0 : v == 1 ? 1 : 2]++;
          pcs[r][c <= 3 ? c : c == 0xFFFFFFFFu ? 4 : 5]++;
          if (r > 0 && (c == 2 || c == 3)) {
            const int w1 = c == w1v[r];
            joint[r][w1][v == 0]++; totb[r][bin]++; w1b[r][bin] += w1;
          }
        }
    }
  for (int r = 0; r < NR; r++) {
    printf("row %-42s trials=%llu x0(stale)=%llu x1=%llu xother=%llu | count 0:%llu 1:%llu 2:%llu 3:%llu unwritten:%llu other:%llu\n",
           rn[r], xs[r][0] + xs[r][1] + xs[r][2], xs[r][0], xs[r][1], xs[r][2],
           pcs[r][0], pcs[r][1], pcs[r][2], pcs[r][3], pcs[r][4], pcs[r][5]);
    if (r == 0) continue;
    printf("    warp1-first=%llu (x0 %llu, x1 %llu)  warp2-first=%llu (x0 %llu, x1 %llu)\n",
           joint[r][1][0] + joint[r][1][1], joint[r][1][1], joint[r][1][0], joint[r][0][0] + joint[r][0][1], joint[r][0][1], joint[r][0][0]);
    printf("    warp1-first by %s (cycles):", r >= 5 ? "d2, warp 2's spin before its arrive" : "d, warp 2's spin before st x");
    for (int b = 0; b < NBIN; b++) printf(" %d:%llu/%llu", b * 256, w1b[r][b], totb[r][b]);
    printf("\n");
  }
  return 0;
}
