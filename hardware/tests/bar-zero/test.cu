// T1521: a CTA barrier whose thread count is a register holding 0 at run time (`barrier.sync 1, %r`, `bar.sync 1, %r`).
// PTX: "If no thread count is specified, all threads in the CTA participate in the barrier. When specifying a thread
// count, the value must be a multiple of the warp size. Note that a non-zero thread count is required for
// barrier{.cta}.arrive" (S:26693-26696); "Different warps may execute different forms of the barrier{.cta} instruction
// using the same barrier name and thread count" (S:26739-26740). T894: a runtime 0 on barrier.sync by every arrival acts
// as the omitted count. T1509: one phase whose arrivals omit the count at one line and give it at another raises an
// illegal instruction. Is a runtime 0 the omitted count (completes beside an omitted count, faults beside 64), its own
// operand (faults beside both), or a barrier of no threads (returns at once)?
//
// Every row's count register is the kernel parameter p.c (ptxas sees no constant): question rows run with c = 0, and the
// same kernel with c = 64 or 96 is the row's control, so question and control share one SASS.
//   lines: R barrier.sync 1, %c;  O barrier.sync 1;  E barrier.sync 1, 64;  RB bar.sync 1, %c;  OB bar.sync 1;
//          EB bar.sync 1, 64;  AR barrier.arrive 1, %c;  E96B bar.sync 1, 96;
// kq rows (96 threads, warps 0 and 1 at barrier 1, warp 2 held): in round k warp 0 runs its line, then its lane 0 sets a
// shared flag to k; warp 1 runs its line; warp 2 runs no barrier-1 instruction but polls the flag SPIN_IT times: seen, the
// round is `ret` (warps 0 and 1 completed the phase alone); not seen, warp 2 runs the rescue line (one more arrival), the
// round is `resc`, and it polls again (`lost` if the flag never comes). Every round ends at barrier.sync 2, 96; before it
// one warp (a hash) spins 0-1,023 cycles, so arrival orders vary.
//   kq<R,R,R>   z_all_w3 (c=0)   cal_r64_w3 (c=64: completes with two warps, ret)   cal_r96_w3 (c=96: resc)
//   kq<R,O,O>   zo_w3 (c=0)      fault_r96o_w3 (c=96 beside omitted: T1509's mixed phase, must fault)
//   kq<RB,RB,RB> zb_all_w3 (c=0) cal_rb64_w3 (c=64: ret)
//   kq<RB,OB,OB> zob_w3 (c=0)    fault_rb96o_w3 (c=96: must fault)
// km rows (64 threads, global or shared words, _g/_s): every thread stores k to its word; warp o (a hash bit) runs line A,
// the other line B; every thread then loads a word of the other warp, which must be k (stale_o: loads by warp o, stale_e:
// by the other). Each warp's lane 0 records its clock just before its line (omit_first: warp o's was earlier, of timed).
//   km<R,R>   m_zz (c=0)   cal_m_rr64 (c=64)
//   km<R,O>   m_zo (c=0)   fault_m_r64o (c=64 beside omitted: must fault)
//   km<R,E>   m_ze (c=0)   cal_m_r64e (c=64 beside a literal 64: completes)
//   km<RB,OB> m_zob (c=0)  fault_m_rb64o (c=64: must fault)
//   km<RB,EB> m_zeb (c=0)  cal_m_rb64e (c=64)
//   km<R,AR>  m_za (c=0: barrier.arrive with a runtime 0, outside PTX's range): the other warp stores, arrives; warp o
//             syncs, loads; the round ends at barrier.sync 2, 64.  cal_m_ra64 (c=64)
//   cal_nobar: no barrier (loads must go stale: the window)
// ko rows (64 threads, no hash): warp 0 runs line A; warp 1 spins LATE_CYC cycles, then runs line B: every CTA in that
// order, so a launch that completes had no fault in that order anywhere.
//   ko<R,O> ord_zo (c=0)  ordc_r64o (c=64: must fault)     ko<O,R> ord_oz (c=0)
//   ko<R,E> ord_ze (c=0)  ordc_r64e (c=64: completes)      ko<E,R> ord_ez (c=0)
// Added for run 2: cal_rb96_w3 (kq<RB,RB,RB> at c=96: resc), ordc_e_r64 (ko<E,R> at 64: completes), ordc_o_r64
// (ko<O,R> at 64: T1509's mix, must fault); mix_m_r32e (km<R,E> at c=32: a register 32 beside a literal 64), mix_r32e
// (ko<R,E> at 32), mix_e_r32 (ko<E,R> at 32): two different nonzero counts in one phase, outside PTX (S:26739-26740).
// kl rows (literal, one launch of LIT_ROUNDS rounds, each warp's line then barrier.sync 2, 64; run last, one process
// each): kl<RB> lit_rb64_w2 (c=64: completes), lit_rb0_w2 (c=0: both warps at one bar.sync line), c48_w2 (c=48, not a multiple of 32), c96_w2 (c=96 > the CTA's 64);
// kl<E96B> c96lit_w2 (a literal 96: ptxas takes it, a literal 48 it rejects); hang_lone_w2 (one CTA, kl<RB> with warp 1
// going straight to barrier 2, c=64: a sure hang).
// Output, one line per row: done (rounds completed, summed over CTAs), ret, resc, lost, reads_o, stale_o, reads_e,
// stale_e, newer, omit_first, timed.
// Usage: test [LAUNCHES [ROW]]: the row ROW names (a kl row as one launch), or without ROW every kq, km and ko row. "test sanity": a vector add (GPU health). "test jit PTX [CUBIN]": the driver's JIT on PTX.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <chrono>
#include <thread>
#include <unistd.h>
#include <cuda.h>
#include <cuda_runtime.h>

#ifndef ROUNDS
#define ROUNDS 512
#endif
#define WATCHDOG_S 20.0
#define HANG_WATCHDOG_S 10.0
#ifndef LIT_ROUNDS
#define LIT_ROUNDS 8192
#endif
#define LATE_CYC 20000
#define SPIN_IT (1u << 14)
#define LOST_IT (1u << 22)

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); fflush(stdout); std::exit(2); } } while (0)

enum { L_R, L_O, L_E, L_RB, L_OB, L_EB, L_AR, L_E96B, L_NONE };

struct Res { unsigned long long done, ret, resc, lost, reads_o, stale_o, reads_e, stale_e, newer, omit_first, timed; };
struct P { unsigned* g; Res* res; unsigned rounds, seed, c; };

__host__ __device__ __forceinline__ unsigned mix32(unsigned x) {
  x ^= x >> 16; x *= 0x7feb352dU; x ^= x >> 15; x *= 0x846ca68bU; x ^= x >> 16; return x;
}
__device__ __forceinline__ void spin(long long d) { const long long t0 = clock64(); while (clock64() - t0 < d) { } }
__device__ __forceinline__ unsigned ldv(const unsigned* a) {
  unsigned x; asm volatile("ld.volatile.shared.u32 %0, [%1];" : "=r"(x) : "r"((unsigned)__cvta_generic_to_shared(a)) : "memory"); return x;
}
__device__ __forceinline__ void stv(unsigned* a, unsigned x) {
  asm volatile("st.volatile.shared.u32 [%0], %1;" :: "r"((unsigned)__cvta_generic_to_shared(a)), "r"(x) : "memory");
}

template <int L> __device__ __forceinline__ void line(unsigned c) {
  if constexpr (L == L_R) asm volatile("barrier.sync 1, %0;" :: "r"(c) : "memory");
  else if constexpr (L == L_O) asm volatile("barrier.sync 1;" ::: "memory");
  else if constexpr (L == L_E) asm volatile("barrier.sync 1, 64;" ::: "memory");
  else if constexpr (L == L_RB) asm volatile("bar.sync 1, %0;" :: "r"(c) : "memory");
  else if constexpr (L == L_OB) asm volatile("bar.sync 1;" ::: "memory");
  else if constexpr (L == L_EB) asm volatile("bar.sync 1, 64;" ::: "memory");
  else if constexpr (L == L_AR) asm volatile("barrier.arrive 1, %0;" :: "r"(c) : "memory");
  else if constexpr (L == L_E96B) asm volatile("bar.sync 1, 96;" ::: "memory");
}

// 96 threads: warps 0 and 1 at barrier 1, warp 2 held with a rescue
template <int L0, int L1, int LR>
__global__ void __launch_bounds__(96) kq(P p) {
  __shared__ unsigned flag;
  const unsigned tid = threadIdx.x, w = tid >> 5, lane = tid & 31, cta = blockIdx.x;
  const unsigned c = p.c;
  if (tid == 0) flag = 0;
  __syncthreads();
  unsigned long long ret = 0, resc = 0, lost = 0;
  for (unsigned k = 1; k <= p.rounds; ++k) {
    const unsigned h = mix32(k ^ (cta << 12) ^ p.seed);
    if (w == h % 3) spin((h >> 8) & 1023);
    if (w == 0) {
      line<L0>(c);
      if (lane == 0) stv(&flag, k);
    } else if (w == 2) {
      unsigned it = 0;
      bool seen;
      while (!(seen = ldv(&flag) == k) && ++it < SPIN_IT) { }
      if (seen) ret++;
      else {
        __syncwarp();
        line<LR>(c);
        resc++;
        it = 0;
        while (!(seen = ldv(&flag) == k) && ++it < LOST_IT) { }
        lost += !seen;
      }
    } else {
      line<L1>(c);
    }
    asm volatile("barrier.sync 2, 96;" ::: "memory");
  }
  if (lane == 0 && w == 0) atomicAdd(&p.res->done, (unsigned long long)p.rounds);
  if (lane == 0 && w == 2) { atomicAdd(&p.res->ret, ret); atomicAdd(&p.res->resc, resc); atomicAdd(&p.res->lost, lost); }
}

// 64 threads exchanging words across barrier 1: warp o runs line A, the other line B (L_AR: the other produces and arrives)
template <int LA, int LB, int SP>
__global__ void __launch_bounds__(64) km(P p) {
  __shared__ unsigned sh[2 * 64];
  __shared__ long long clk[2][2];
  const unsigned tid = threadIdx.x, w = tid >> 5, lane = tid & 31, cta = blockIdx.x;
  const unsigned c = p.c;
  unsigned* buf = SP ? sh : p.g + (size_t)cta * 2 * 64;
  sh[tid] = 0; sh[64 + tid] = 0;
  __syncthreads();
  unsigned long long ro = 0, so = 0, re = 0, se = 0, nw = 0, of = 0, tm = 0;
  const unsigned rl = (lane + 1) & 31;
  for (unsigned k = 1; k <= p.rounds; ++k) {
    const unsigned h = mix32(k ^ (cta << 12) ^ p.seed);
    if (w == (h & 1)) spin((h >> 8) & 1023);
    const unsigned o = (h >> 1) & 1;
    const unsigned b = k & 1;
    unsigned* mine = buf + b * 64 + tid;
    const unsigned* theirs = buf + b * 64 + (w ^ 1) * 32 + rl;
    unsigned v = k;
    const bool ow = w == o;
    if constexpr (LB != L_AR) {
      if constexpr (SP) asm volatile("st.shared.u32 [%0], %1;" :: "r"((unsigned)__cvta_generic_to_shared(mine)), "r"(k) : "memory");
      else asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(mine)), "r"(k) : "memory");
      if (lane == 0) clk[b][w] = clock64();
      if (ow) line<LA>(c); else line<LB>(c);
      if constexpr (SP) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(v) : "r"((unsigned)__cvta_generic_to_shared(theirs)) : "memory");
      else asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(theirs)) : "memory");
      if (ow) { ro++; so += v != k; } else { re++; se += v != k; }
      nw += v > k;
      if (LA != L_NONE && lane == 0 && ow) { tm++; of += clk[b][w] < clk[b][w ^ 1]; }
    } else {   // warp o consumes (line A), the other stores and arrives (line B)
      if (!ow) {
        if constexpr (SP) asm volatile("st.shared.u32 [%0], %1;" :: "r"((unsigned)__cvta_generic_to_shared(mine)), "r"(k) : "memory");
        else asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(mine)), "r"(k) : "memory");
        if (lane == 0) clk[b][w] = clock64();
        line<LB>(c);
      } else {
        if (lane == 0) clk[b][w] = clock64();
        line<LA>(c);
        if constexpr (SP) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(v) : "r"((unsigned)__cvta_generic_to_shared(theirs)) : "memory");
        else asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(theirs)) : "memory");
        ro++; so += v != k; nw += v > k;
        if (lane == 0) { tm++; of += clk[b][w] < clk[b][w ^ 1]; }
      }
      asm volatile("barrier.sync 2, 64;" ::: "memory");
    }
  }
  atomicAdd(&p.res->reads_o, ro); atomicAdd(&p.res->stale_o, so);
  atomicAdd(&p.res->reads_e, re); atomicAdd(&p.res->stale_e, se);
  atomicAdd(&p.res->newer, nw); atomicAdd(&p.res->omit_first, of); atomicAdd(&p.res->timed, tm);
  if (tid == 0) atomicAdd(&p.res->done, (unsigned long long)p.rounds);
}

// 64 threads, fixed order: warp 0 line A, warp 1 LATE_CYC later line B
template <int LA, int LB>
__global__ void __launch_bounds__(64) ko(P p) {
  const unsigned w = threadIdx.x >> 5;
  const unsigned c = p.c;
#pragma unroll 1
  for (unsigned k = 1; k <= p.rounds; ++k) {
    if (w == 0) line<LA>(c);
    else { spin(LATE_CYC); line<LB>(c); }
  }
  if (threadIdx.x == 0) atomicAdd(&p.res->done, (unsigned long long)p.rounds);
}

// literal rows: 64 threads, both warps at line L (LONE: warp 1 skips it), then barrier.sync 2, 64
template <int L, int LONE>
__global__ void __launch_bounds__(64) kl(P p) {
  const unsigned w = threadIdx.x >> 5;
  const unsigned c = p.c;
#pragma unroll 1
  for (unsigned k = 1; k <= p.rounds; ++k) {
    if (!LONE || w == 0) line<L>(c);
    asm volatile("barrier.sync 2, 64;" ::: "memory");
  }
  if (threadIdx.x == 0) atomicAdd(&p.res->done, (unsigned long long)p.rounds);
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

struct Row { const char* name; void (*k)(P); int threads, per_sm; unsigned c; bool lit; int ctas; };
#define RQ(nm, A, B, R, C) Row{nm, kq<A, B, R>, 96, 16, C, false, 0}
#define RM(nm, A, B, C) Row{nm "_g", km<A, B, 0>, 64, 16, C, false, 0}, Row{nm "_s", km<A, B, 1>, 64, 16, C, false, 0}
#define RO(nm, A, B, C) Row{nm, ko<A, B>, 64, 16, C, false, 0}
#define RL(nm, L, LONE, C, PER, CTAS) Row{nm, kl<L, LONE>, 64, PER, C, true, CTAS}
static const Row rows[] = {
  RQ("cal_r64_w3", L_R, L_R, L_R, 64), RQ("cal_r96_w3", L_R, L_R, L_R, 96), RQ("z_all_w3", L_R, L_R, L_R, 0),
  RQ("cal_rb64_w3", L_RB, L_RB, L_RB, 64), RQ("zb_all_w3", L_RB, L_RB, L_RB, 0),
  RQ("zo_w3", L_R, L_O, L_O, 0), RQ("zob_w3", L_RB, L_OB, L_OB, 0),
  RM("cal_nobar", L_NONE, L_NONE, 0),
  RM("cal_m_rr64", L_R, L_R, 64), RM("m_zz", L_R, L_R, 0),
  RM("cal_m_r64e", L_R, L_E, 64), RM("cal_m_rb64e", L_RB, L_EB, 64), RM("cal_m_ra64", L_R, L_AR, 64),
  RM("m_zo", L_R, L_O, 0), RM("m_zob", L_RB, L_OB, 0),
  RO("ord_zo", L_R, L_O, 0), RO("ord_oz", L_O, L_R, 0), RO("ordc_r64e", L_R, L_E, 64),
  RM("m_ze", L_R, L_E, 0), RM("m_zeb", L_RB, L_EB, 0),
  RO("ord_ze", L_R, L_E, 0), RO("ord_ez", L_E, L_R, 0),
  RM("m_za", L_R, L_AR, 0),
  // fault controls (T1509's mixed phase), in the question rows' own kernels
  RQ("fault_r96o_w3", L_R, L_O, L_O, 96), RQ("fault_rb96o_w3", L_RB, L_OB, L_OB, 96),
  RM("fault_m_r64o", L_R, L_O, 64), RM("fault_m_rb64o", L_RB, L_OB, 64), RO("ordc_r64o", L_R, L_O, 64),
  // added for run 2 (a checker's finding: no row put two different nonzero counts in one phase): controls the first run
  // lacked, then 32 in a register beside a literal 64 (outside PTX's "same thread count", S:26739-26740), one launch
  // each, run last: a fault says the machine compares nonzero counts too
  RQ("cal_rb96_w3", L_RB, L_RB, L_RB, 96), RO("ordc_e_r64", L_E, L_R, 64), RO("ordc_o_r64", L_O, L_R, 64),
  RM("mix_m_r32e", L_R, L_E, 32), RO("mix_r32e", L_R, L_E, 32), RO("mix_e_r32", L_E, L_R, 32),
  // literal rows, one launch each, run last
  RL("lit_rb64_w2", L_RB, 0, 64, 16, 0), RL("lit_rb0_w2", L_RB, 0, 0, 16, 0), RL("c48_w2", L_RB, 0, 48, 1, 0), RL("c96_w2", L_RB, 0, 96, 1, 0),
  RL("c96lit_w2", L_E96B, 0, 0, 1, 0), RL("hang_lone_w2", L_RB, 1, 64, 1, 1),
};

int main(int argc, char** argv) {
  if (argc > 1 && !strcmp(argv[1], "sanity")) return sanity();
  if (argc > 2 && !strcmp(argv[1], "jit")) return jit(argv[2], argc > 3 ? argv[3] : nullptr);
  const int L = argc > 1 ? atoi(argv[1]) : 16;
  const char* F = argc > 2 ? argv[2] : nullptr;
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device name=\"%s\" cc=%d.%d sms=%d driver=%d rounds=%d lit_rounds=%d launches=%d spin_it=%u\n", prop.name,
         prop.major, prop.minor, prop.multiProcessorCount, drv, ROUNDS, LIT_ROUNDS, L, SPIN_IT);
  for (const Row& r : rows) CK(cudaFuncSetAttribute(r.k, cudaFuncAttributeMaxDynamicSharedMemorySize, 0));   // load every kernel first
  const int sms = prop.multiProcessorCount;
  unsigned* g; CK(cudaMalloc(&g, (size_t)sms * 16 * 2 * 64 * 4));
  Res* res; CK(cudaMalloc(&res, sizeof(Res)));
  for (const Row& r : rows) {
    if (F ? strcmp(F, r.name) != 0 : r.lit) continue;   // ROW names one row exactly; without it, every non-literal row
    const int ctas = r.ctas ? r.ctas : sms * r.per_sm;
    const int launches = r.lit ? 1 : L;
    const unsigned rounds = r.ctas ? 4 : r.lit ? LIT_ROUNDS : ROUNDS;
    CK(cudaMemset(res, 0, sizeof(Res)));
    for (int l = 0; l < launches; ++l) {
      CK(cudaMemset(g, 0, (size_t)ctas * 2 * 64 * 4));
      P p{g, res, rounds, 0x9E3779B9u * (unsigned)(l + 1), r.c};
      cudaEvent_t ev; CK(cudaEventCreate(&ev));
      r.k<<<ctas, r.threads>>>(p);
      CK(cudaGetLastError());
      CK(cudaEventRecord(ev));
      const auto t0 = std::chrono::steady_clock::now();
      const double wd = r.lit ? HANG_WATCHDOG_S : WATCHDOG_S;
      for (;;) {
        const cudaError_t e = cudaEventQuery(ev);
        if (e == cudaSuccess) break;
        if (e != cudaErrorNotReady) {
          printf("row %s c=%u ERROR launch=%d %s: %s\n", r.name, r.c, l, cudaGetErrorName(e), cudaGetErrorString(e)); fflush(stdout);
          std::exit(2);
        }
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > wd) {
          printf("row %s c=%u HANG launch=%d ctas=%d threads=%d (no completion in %.0f s)\n", r.name, r.c, l, ctas, r.threads, wd); fflush(stdout);
          _exit(3);
        }
        std::this_thread::sleep_for(std::chrono::microseconds(200));
      }
      CK(cudaEventDestroy(ev));
    }
    Res h; CK(cudaMemcpy(&h, res, sizeof(Res), cudaMemcpyDeviceToHost));
    const unsigned long long want = (unsigned long long)rounds * ctas * launches;
    printf("row %s c=%u launches=%d ctas=%d threads=%d done=%llu/%llu ret=%llu resc=%llu lost=%llu reads_o=%llu stale_o=%llu "
           "reads_e=%llu stale_e=%llu newer=%llu omit_first=%llu timed=%llu\n", r.name, r.c, launches, ctas, r.threads, h.done,
           want, h.ret, h.resc, h.lost, h.reads_o, h.stale_o, h.reads_e, h.stale_e, h.newer, h.omit_first, h.timed);
    fflush(stdout);
  }
  return 0;
}
