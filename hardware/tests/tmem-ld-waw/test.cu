// T1520: a thread writes what its own pending tcgen05.ld uses before tcgen05.wait::ld. PTX: "For tcgen05.ld, an
// intra-thread ordering through true register dependency will be respected regardless of the presence or absence of
// other forms of synchronization. ... To enforce such memory orderings and avoiding anti-dependency hazards around
// tcgen05.ld, tcgen05.wait::ld must be used" (S:41396-41404). Litmus: tcgen05/ld-dest-write-before-wait-ld (bad).
//
// One CTA per SM (512 Tensor Memory columns), 160 threads: warp 0 measures, warp 4 (the same lane quarter, Tensor Memory
// lanes 0-31) overwrites in the calibration; warps 1-3 only meet the CTA barriers. Columns: the cell 0..W-1 (W 32 or 64),
// the alternate cell 64..64+W-1, the queue 128..191, MMA D 256..511 (M 128, N 256). Per trial t (tag = base + t):
//   warp 0: tcgen05.st A = 0x40000000|tag to the cell (R_ADDR: C = 0x20000000|tag to the alternate cell); wait::st;
//   both:   tcgen05.fence::before_thread_sync; bar.sync 1, 64; tcgen05.fence::after_thread_sync   (rendezvous)
//   warp 0: [lane 0: MMA MMAs into D]; [QL queued x32 loads of the queue columns]; the question block (one asm
//           statement, qasm.h); every check after it; then the rendezvous again.
// Rows (the question block):
//   R_ST    tcgen05.ld xW {r}, [cell]; tcgen05.st xW [cell], {s...}; tcgen05.wait::ld   (s_j = 0x805b0000|j, W
//           registers loaded once before the trials) the same thread's store over the cells of its pending load.
//           hit: r[j] read s_j (the store overtook the load).
//   R_ADDR  tcgen05.ld xW {r}, [a]; @p add.u32 a, a, 64; tcgen05.wait::ld      (p true at run time)
//           the load's address register overwritten. hit: r read C (the load used the new address).
//   R_PMOV  tcgen05.ld xW {r}, [cell]; @p mov.b32 r[j], NEW (j in OVW); tcgen05.wait::ld    (p true at run time)
//           the load's destination registers overwritten. hit: r[j] read A (the load's value landed after the mov).
//   R_XW    tcgen05.ld xW {r}, [cell]; st.volatile.shared flag = tag; tcgen05.wait::ld; warp 4 polls the flag, then
//           tcgen05.st xW [cell], {B...} (rows _xm: lane 0 an MMA, M 128, N W, zero operands, no accumulate, writing 0
//           to the cells, then commit and wait): the late-load calibration. hit: the load read B (or 0), so it read its cells after
//           another warp saw the flag stored after the load's issue and stored: a load pending at its cells that long.
//   R_XWR   R_XW with ld.volatile.shared rb = flag after the flag store (rb folded into r), which keeps 12.9-13.2's flag
//           store above every wait on the load; 13.3 keeps it there without (audit.py says which kernel of a build counts).
// followup: R_ST, a load of column 0 after wait::st read the store's value (the store lands); R_ADDR, a second load at
// the added address read C; R_XW, R_XWR, warp 0's load of column 0 after the trial's
// closing rendezvous read warp 4's overwrite (the detector: the overwrite lands). Counts per row: words checked, expected (the value program order gives: A, or B in a register R_PMOV overwrote), hit
// (the row's question outcome above), garbage (neither), tmo (warp 4's bounded poll gave up), mma_tmo (the end-of-launch
// MMA drain gave up). Rows: <row>_x<W>_q<QL>[_m4]: width W, QL queued x32 loads ahead, 4 MMAs per trial ahead.
// Usage: test [LAUNCHES [ROW]]: every row (or the one ROW names). "test sanity": a vector add (GPU health).
// "test jit PTX [CUBIN]": the driver's JIT on PTX, printing its error log, writing the cubin if it compiles. "test list":
// the rows' names.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <chrono>
#include <thread>
#include <unistd.h>
#include <cuda.h>
#include <cuda_runtime.h>
#include "qasm.h"

#define DEV __device__ __forceinline__
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); fflush(stdout); std::exit(2); } } while (0)
#define TRIALS 1024
#define POLL_MAX (1u << 16)
#define WATCHDOG_S 20.0
#define SMEM (48 * 1024)

enum { R_ST, R_ADDR, R_PMOV, R_XW, R_XWR };
#define BST(j) (0x80000000u | 0x5b0000u | (unsigned)(j))   // R_ST's store values, one per column
enum { C_WORDS, C_EXP, C_HIT, C_GARB, C_TMO, C_MMATMO, C_SINK, C_HIT2, C_N };
struct P { unsigned long long* cnt; unsigned base; unsigned one; int mma, qs, xm; };

DEV void wait_st() { asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory"); }
DEV void wait_ld() { asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory"); }
DEV void rendezvous() {
  asm volatile("tcgen05.fence::before_thread_sync;\n\tbar.sync 1, 64;\n\ttcgen05.fence::after_thread_sync;" ::: "memory");
}
template <int W> DEV void st_rep(uint32_t a, uint32_t v) { if constexpr (W == 32) ST_REP32(a, v); else ST_REP64(a, v); }
DEV void mma(uint32_t d, uint64_t ad, uint64_t bd, uint32_t idesc, uint32_t acc) {   // acc 0: D = A x B (no accumulate)
  asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\ttcgen05.mma.cta_group::1.kind::f16 [%0], %1, %2, %3, p;\n\t}"
               :: "r"(d), "l"(ad), "l"(bd), "r"(idesc), "r"(acc) : "memory");
}

template <int ROW, int W, int QL>
__global__ void __launch_bounds__(160, 1) k(P p) {
  extern __shared__ __align__(1024) uint8_t dsm[];
  __shared__ uint32_t s_ta;
  __shared__ __align__(8) unsigned long long s_mb, s_mb2;
  __shared__ __align__(128) uint32_t s_flag;
  __shared__ __align__(128) uint32_t s_b[64];
  const int tid = threadIdx.x, w = tid >> 5, lane = tid & 31;
  const uint32_t mb = (uint32_t)__cvta_generic_to_shared(&s_mb), fs = (uint32_t)__cvta_generic_to_shared(&s_flag);
  const uint32_t tas = (uint32_t)__cvta_generic_to_shared(&s_ta), mb2 = (uint32_t)__cvta_generic_to_shared(&s_mb2);
  const uint32_t sa = (uint32_t)__cvta_generic_to_shared(dsm);
  const uint64_t ad = (uint64_t)((sa >> 4) & 16383u) | 0x4000404000010000ull;   // T1508's descriptors: K-major,
  const uint64_t bd = (uint64_t)(((sa + 16384u) >> 4) & 16383u) | 0x4000404000010000ull;   // 128-byte swizzle
  for (int i = tid; i < SMEM / 4; i += 160) ((uint32_t*)dsm)[i] = 0;   // zero operands: an MMA without accumulate writes 0
  if (tid < 64) s_b[tid] = BST(tid);
  if (tid == 0) {
    s_flag = 0;
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;\n\tmbarrier.init.shared::cta.b64 [%1], 1;" :: "r"(mb), "r"(mb2) : "memory");
    asm volatile("fence.proxy.async.shared::cta;" ::: "memory");   // the zeroed operands, for the MMAs' async proxy
  }
  if (w == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 512;" :: "r"((uint32_t)__cvta_generic_to_shared(&s_ta)) : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  const uint32_t ta = s_ta, cell = ta, alt = ta + 64, qcol = ta + 128;
  unsigned long long words = 0, exp = 0, hit = 0, garb = 0, tmo = 0, hit2 = 0;
  uint32_t sink = 0;
  if (w == 0) {
    uint32_t q[2][32], sb[W];   // sb: R_ST's store sources, loaded once (volatile, so ptxas neither merges nor folds them)
#pragma unroll
    for (int j = 0; j < W; j++)
      asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(sb[j]) : "r"((uint32_t)__cvta_generic_to_shared(&s_b[j])) : "memory");
#pragma unroll
    for (int i = 0; i < 2; i++)
#pragma unroll
      for (int j = 0; j < 32; j++) q[i][j] = 0;
#pragma unroll 1
    for (int t = 0; t < TRIALS; t++) {
      const uint32_t tag = p.base + (uint32_t)t, A = 0x40000000u | tag, B = 0x80000000u | tag, C = 0x20000000u | tag;
      st_rep<W>(cell, A);
      if (ROW == R_ADDR) st_rep<W>(alt, C);
      wait_st();
      rendezvous();
      if (lane == 0) for (int m = 0; m < p.mma; m++) mma(ta + 256, ad, bd, 0x08400010u, 1u);
      __syncwarp();
      for (int i = 0; i < p.qs; i++) st_rep<32>(qcol + 64, tag);   // the store queue ahead of the load, columns 192-223
      // the queued loads last: before the store queue's loop, ptxas awaited them at its branch (run 1)
      if constexpr (QL >= 1) QLD32(q[0], qcol);
      if constexpr (QL >= 2) QLD32(q[1], qcol + 32);
      uint32_t r[W];
      uint32_t a = cell;
      if constexpr (ROW == R_ADDR)   // the question's own copy of the address, reloaded, so that only the add's result
        asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(a) : "r"(tas) : "memory");   // is live after it
      if constexpr (ROW == R_ST) { if constexpr (W == 32) Q_ST32(r, cell, sb); else Q_ST64(r, cell, sb); }
      else if constexpr (ROW == R_ADDR) { if constexpr (W == 32) Q_ADDR32(r, a, p.one, 64u); else Q_ADDR64(r, a, p.one, 64u); }
      else if constexpr (ROW == R_PMOV) {
#pragma unroll
        for (int j = 0; j < W; j++) r[j] = 0;
        if constexpr (W == 32) Q_PMOV32(r, cell, p.one, B); else Q_PMOV64(r, cell, p.one, B);
      } else if constexpr (ROW == R_XW) { if constexpr (W == 32) Q_XW32(r, cell, fs, tag); else Q_XW64(r, cell, fs, tag); }
      else {
        uint32_t rb;
        if constexpr (W == 32) Q_XWR32(r, rb, cell, fs, tag); else Q_XWR64(r, rb, cell, fs, tag);
#pragma unroll
        for (int j = 0; j < W; j++) r[j] ^= rb ^ tag;   // rb == tag: no change, but every use of r now follows the flag
      }
      if (ROW == R_ST) wait_st();
      const uint32_t other = ROW == R_ADDR ? C : B;
#pragma unroll
      for (int j = 0; j < W; j++) {
        bool ov = false;
        if constexpr (ROW == R_PMOV) {
          constexpr int OV[] = {0, 7, 16, 31, 40, 63};
#pragma unroll
          for (int i = 0; i < (W == 32 ? 4 : 6); i++) ov |= j == OV[i];
        }
        // want: program order (A, or B in a register R_PMOV overwrote); hit: the row's question outcome
        const uint32_t want = ov ? B : A, bad = ov ? A : ROW == R_ST ? BST(j) : (ROW == R_XW || ROW == R_XWR) && p.xm ? 0u : other;
        words++; exp += r[j] == want; hit += r[j] == bad; garb += r[j] != want && r[j] != bad;
      }
      if constexpr (ROW == R_ST) {   // the detector: after wait::st, a load of column 0 reads the store's value
        uint32_t s1;
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n\ttcgen05.wait::ld.sync.aligned;" : "=r"(s1) : "r"(cell) : "memory");
        hit2 += s1 == BST(0);
      }
      if constexpr (ROW == R_ADDR) {   // a second load at the added address keeps a in a uniform register
        uint32_t s1;
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n\ttcgen05.wait::ld.sync.aligned;" : "=r"(s1) : "r"(a) : "memory");
        hit2 += s1 == C;
      }
      // the queue's registers, consumed through the measured load's result so ptxas cannot hoist their wait above it
#pragma unroll
      for (int i = 0; i < QL; i++)
#pragma unroll
        for (int j = 0; j < 32; j++) sink ^= q[i][j] + r[j % W];
      rendezvous();
      if constexpr (ROW == R_XW || ROW == R_XWR) {   // the detector: warp 4's overwrite landed (B, or 0 from the MMA)
        uint32_t s1;
        asm volatile("tcgen05.ld.sync.aligned.32x32b.x1.b32 {%0}, [%1];\n\ttcgen05.wait::ld.sync.aligned;" : "=r"(s1) : "r"(cell) : "memory");
        hit2 += s1 == (p.xm ? 0u : B);
      }
    }
  } else if (w == 4) {
#pragma unroll 1
    for (int t = 0; t < TRIALS; t++) {
      const uint32_t tag = p.base + (uint32_t)t;
      rendezvous();
      if (ROW == R_XW || ROW == R_XWR) {
        uint32_t v = 0, it = 0;
        do { asm volatile("ld.volatile.shared::cta.u32 %0, [%1];" : "=r"(v) : "r"(fs) : "memory"); } while (v != tag && ++it < POLL_MAX);
        tmo += v != tag;
        __syncwarp();
        if (!p.xm) { st_rep<W>(cell, 0x80000000u | tag); wait_st(); }
        else {   // an MMA (M 128, N W, zero operands, no accumulate) writes 0 to the cells; waited for by a commit
          if (lane == 0) {
            mma(cell, ad, bd, W == 32 ? 0x08080010u : 0x08100010u, 0u);
            asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(mb2) : "memory");
          }
          __syncwarp();
          uint32_t done = 0, it2 = 0;
          while (!done && ++it2 < (1u << 24))
            asm volatile("{\n\t.reg .pred p;\n\tmbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2;\n\tselp.u32 %0, 1, 0, p;\n\t}" : "=r"(done) : "r"(mb2), "r"((uint32_t)t & 1u) : "memory");
          tmo += !done;
        }
      }
      rendezvous();
    }
  }
  // drain the MMAs before the dealloc: a commit tracks every earlier MMA of the thread
  if (w == 0 && p.mma) {
    if (lane == 0) asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];" :: "r"(mb) : "memory");
    __syncwarp();
    uint32_t done = 0, it = 0;
    while (!done && ++it < (1u << 24))
      asm volatile("{\n\t.reg .pred p;\n\tmbarrier.try_wait.parity.shared::cta.b64 p, [%1], 0;\n\tselp.u32 %0, 1, 0, p;\n\t}" : "=r"(done) : "r"(mb) : "memory");
    if (!done && lane == 0) atomicAdd(&p.cnt[C_MMATMO], 1ull);
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (w == 0) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 512;" :: "r"(ta) : "memory");
  if (w == 0) { atomicAdd(&p.cnt[C_WORDS], words); atomicAdd(&p.cnt[C_EXP], exp); atomicAdd(&p.cnt[C_HIT], hit); atomicAdd(&p.cnt[C_GARB], garb); atomicAdd(&p.cnt[C_SINK], sink); atomicAdd(&p.cnt[C_HIT2], hit2); }
  if (w == 4) atomicAdd(&p.cnt[C_TMO], tmo);
}

__global__ void vadd(const float* a, const float* b, float* c, int n) {
  int i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i < n) c[i] = a[i] + b[i];
}
static int sanity() {
  const int n = 1 << 20;
  std::vector<float> ha(n), hb(n), hc(n);
  for (int i = 0; i < n; ++i) { ha[i] = i; hb[i] = 2 * i; }
  float *a, *b, *c;
  CK(cudaMalloc(&a, n * 4)); CK(cudaMalloc(&b, n * 4)); CK(cudaMalloc(&c, n * 4));
  CK(cudaMemcpy(a, ha.data(), n * 4, cudaMemcpyHostToDevice)); CK(cudaMemcpy(b, hb.data(), n * 4, cudaMemcpyHostToDevice));
  vadd<<<(n + 255) / 256, 256>>>(a, b, c, n);
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(hc.data(), c, n * 4, cudaMemcpyDeviceToHost));
  for (int i = 0; i < n; ++i) if (hc[i] != 3.0f * i) { printf("SANITY FAIL at %d\n", i); return 1; }
  printf("SANITY OK\n");
  return 0;
}

static int jit(const char* ptxf, const char* cubinf) {
  FILE* f = fopen(ptxf, "rb"); if (!f) { printf("no %s\n", ptxf); return 2; }
  std::vector<char> ptx; char b[65536]; size_t m;
  while ((m = fread(b, 1, sizeof b, f)) > 0) ptx.insert(ptx.end(), b, b + m);
  fclose(f); ptx.push_back(0);
  CUdevice d; CUcontext c; int v;
  if (cuInit(0) || cuDeviceGet(&d, 0) || cuDevicePrimaryCtxRetain(&c, d) || cuCtxSetCurrent(c) || cuDriverGetVersion(&v)) { printf("driver init failed\n"); return 2; }
  printf("driver %d\n", v);
  static char log[16384], info[16384];
  CUjit_option o[]{CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES, CU_JIT_INFO_LOG_BUFFER, CU_JIT_INFO_LOG_BUFFER_SIZE_BYTES};
  void* ov[]{log, (void*)sizeof log, info, (void*)sizeof info};
  CUlinkState ls; cuLinkCreate(4, o, ov, &ls);
  CUresult r = cuLinkAddData(ls, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(), "in.ptx", 0, nullptr, nullptr);
  void* cubin = nullptr; size_t sz = 0;
  if (r == CUDA_SUCCESS) r = cuLinkComplete(ls, &cubin, &sz);
  const char* s = nullptr; cuGetErrorName(r, &s);
  printf("jit %s\nerror log: %s\ninfo log: %s\n", s ? s : "?", log, info);
  if (r == CUDA_SUCCESS && cubinf) { FILE* q = fopen(cubinf, "wb"); fwrite(cubin, 1, sz, q); fclose(q); printf("cubin %zu bytes\n", sz); }
  cuLinkDestroy(ls);
  return r == CUDA_SUCCESS ? 0 : 1;
}

struct Row { const char* name; void (*k)(P); int mma, qs, xm; };
// <row>_x<W>_q<QL>: plain; _m4: 4 MMAs (N 256) per trial ahead of the queue; _s16: 16 queued x32 stores ahead of the load;
// calibrations also _xm: warp 4 overwrites by an MMA instead of tcgen05.st (with _s16, _m4)
#define RW(nm, R, W, QL) Row{nm "_x" #W "_q" #QL, k<R, W, QL>, 0, 0, 0}, Row{nm "_x" #W "_q" #QL "_m4", k<R, W, QL>, 4, 0, 0}, \
  Row{nm "_x" #W "_q" #QL "_s16", k<R, W, QL>, 0, 16, 0}
#define RC(nm, R, W, QL) RW(nm, R, W, QL), Row{nm "_x" #W "_q" #QL "_xm", k<R, W, QL>, 0, 0, 1}, \
  Row{nm "_x" #W "_q" #QL "_m4_xm", k<R, W, QL>, 4, 0, 1}, Row{nm "_x" #W "_q" #QL "_s16_xm", k<R, W, QL>, 0, 16, 1}
#define RR(nm, R) RW(nm, R, 32, 0), RW(nm, R, 32, 2), RW(nm, R, 64, 0), RW(nm, R, 64, 2)
#define RRC(nm, R) RC(nm, R, 32, 0), RC(nm, R, 32, 2), RC(nm, R, 64, 0), RC(nm, R, 64, 2)
static const Row rows[] = { RRC("xw", R_XW), RRC("xwr", R_XWR), RR("st", R_ST), RR("addr", R_ADDR), RR("pmov", R_PMOV) };

int main(int argc, char** argv) {
  if (argc > 1 && !strcmp(argv[1], "sanity")) return sanity();
  if (argc > 2 && !strcmp(argv[1], "jit")) return jit(argv[2], argc > 3 ? argv[3] : nullptr);
  if (argc > 1 && !strcmp(argv[1], "list")) { for (const Row& r : rows) printf("%s\n", r.name); return 0; }
  const int L = argc > 1 ? atoi(argv[1]) : 16;
  const char* F = argc > 2 ? argv[2] : nullptr;
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  const int sms = prop.multiProcessorCount;
  printf("device name=\"%s\" cc=%d.%d sms=%d driver=%d trials=%d launches=%d\n", prop.name, prop.major, prop.minor, sms, drv, TRIALS, L);
  for (const Row& r : rows) CK(cudaFuncSetAttribute(r.k, cudaFuncAttributeMaxDynamicSharedMemorySize, SMEM));
  unsigned long long* cnt; CK(cudaMalloc(&cnt, C_N * sizeof(unsigned long long)));
  for (const Row& r : rows) {
    if (F && strcmp(F, r.name)) continue;
    CK(cudaMemset(cnt, 0, C_N * sizeof(unsigned long long)));
    const auto t0 = std::chrono::steady_clock::now();
    for (int l = 0; l < L; ++l) {
      P p{cnt, 0x100000u * (unsigned)(l + 1), 1u, r.mma, r.qs, r.xm};
      cudaEvent_t ev; CK(cudaEventCreate(&ev));
      r.k<<<sms, 160, SMEM>>>(p);
      CK(cudaGetLastError()); CK(cudaEventRecord(ev));
      const auto t1 = std::chrono::steady_clock::now();
      for (;;) {
        const cudaError_t e = cudaEventQuery(ev);
        if (e == cudaSuccess) break;
        if (e != cudaErrorNotReady) { printf("row %s ERROR launch=%d %s\n", r.name, l, cudaGetErrorName(e)); fflush(stdout); std::exit(2); }
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count() > WATCHDOG_S) { printf("row %s HANG launch=%d\n", r.name, l); fflush(stdout); _exit(3); }
        std::this_thread::sleep_for(std::chrono::microseconds(200));
      }
      CK(cudaEventDestroy(ev));
    }
    unsigned long long h[C_N]; CK(cudaMemcpy(h, cnt, sizeof h, cudaMemcpyDeviceToHost));
    const double s = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    printf("row %s launches=%d ctas=%d words=%llu expected=%llu hit=%llu garbage=%llu tmo=%llu mma_tmo=%llu followup=%llu secs=%.1f\n", r.name, L, sms,
           h[C_WORDS], h[C_EXP], h[C_HIT], h[C_GARB], h[C_TMO], h[C_MMATMO], h[C_HIT2], s);
    fflush(stdout);
  }
  return 0;
}
