// T1509: a CTA barrier whose thread count is omitted at one line and given at another.
// PTX: with the count omitted "all threads in the CTA participate in the barrier" (S:26692-26694, S:26704-26706);
// "Care must be taken to keep a warp from executing more barrier{.cta} instructions than intended (barrier{.cta}.arrive
// followed by any other barrier{.cta} instruction to the same barrier) prior to the reset of the barrier" (S:26746-26749);
// a warp's repeated arrivals count where both counts are given (T895). Litmus: collectives/
// bar-arrive-then-omitted-sync-two-warps (unseen); Lachesis/SURFACE.md, "An omitted count beside an explicit one".
//
// kq rows (W warps, N = 32 W threads): in round k warp 0 runs its barrier-1 line (below), times it and its lane 0 then
// sets a shared flag to k; in three-warp rows warp 1 runs its own barrier-1 instruction; the held warp H = W - 1 runs no
// barrier-1 instruction. In rescue rows (q_, cal_, cnt_) H polls the flag SPIN_IT times: flag seen, the round is `ret`
// (warp 0 returned with H elsewhere); not seen, H executes the rescue instruction (one more arrival on barrier 1), the
// round is `resc`, and H polls for the flag again (`lost` if it never comes). The bound counts polls, not clock cycles, so
// a time slice given to another process (the SM clock runs on) cannot fire a rescue warp 0's return would have made
// needless: under the counting reading a needless rescue is an extra arrival that deadlocks the CTA. In literal rows (lit_, hang_) H goes
// straight to the round's end, `barrier.sync 2, N`, and is held there until warp 0 arrives: the litmus shape; the launch
// completes (done = rounds x CTAs, LIT_ROUNDS rounds in one launch) or hangs (the host watchdog's HANG). Every round ends with every warp at
// barrier.sync 2, N. Before each round one warp chosen by a hash spins 0-1,023 cycles, so arrival orders vary.
//   barrier-1 lines (warp 0 | warp 1 in three-warp rows | rescue by H):
//   mix     barrier.arrive 1, 64; barrier.sync 1;   |                     | barrier.sync 1;      the question
//   mixbar  bar.arrive 1, 64; bar.sync 1;           |                     | bar.sync 1;          the .aligned spelling
//           (ptxas emits the same machine code as for mix: WARPSYNC.ALL; BAR.ARV 0x1, 0x40; BAR.SYNC.DEFER_BLOCKING 0x1)
//   mix3    barrier.arrive 1, 96; barrier.sync 1;   | barrier.sync 1, 96; | barrier.sync 1;      N = 96, a third warp
//   mix3o   barrier.arrive 1, 96; barrier.sync 1;   | barrier.sync 1;     | barrier.sync 1;
//   both    barrier.arrive 1, 64; barrier.sync 1, 64;|                    | barrier.sync 1, 64;  T895's shape: returns
//   both3   barrier.arrive 1, 96; barrier.sync 1, 96;| barrier.sync 1, 96; | barrier.sync 1, 96;
//   lone    barrier.sync 1;                         |                     | barrier.sync 1;      held: rescued / hangs
//   cnt     barrier.sync 1;                         | barrier.sync 1;     | barrier.sync 1;      one kernel launched with
//           64 threads (no held warp: both warps at the line) and 96 (warp 2 held): is the count the launch's?
// km rows (two warps, 64 threads, global or shared words): each round one warp chosen by a hash spins first; each warp's
// lane 0 records its clock just before its barrier-1 line (shared, published by the barrier) so the host learns which line
// came first (`omit_first`: the omitted-count line's clock was the earlier).
//   so      every thread stores k to its word, then warp o (a hash bit) runs barrier.sync 1; and the other barrier.sync 1,
//           64; then each thread loads a word of the other warp, which must be k (stale_o: loads by warp o, stale_e: by the
//           other). Must complete once both came and publish each side's store.
//   ao      producer warp p (a hash bit) stores k, barrier.arrive 1, 64; the consumer runs barrier.sync 1; and loads a
//           producer word (stale_o counts). The round ends with barrier.sync 2, 64. aobar: bar.arrive 1, 64 against bar.sync 1.
//   cal_nobar  so with no barrier: loads must go stale (the window).
//   cal_late   ao with the producer's store after its arrive and a 2,000-cycle spin: the consumer's loads must often go
//              stale (T1468: with no spin, a store right after the arrive rarely did).
// ko rows (added after the first run, which faulted every phase mixing the two forms): every CTA in the same order,
// the later warp spinning LATE_CYC cycles first, so a launch that completes had no fault in that order anywhere.
//   ord_eo  warp 0 barrier.sync 1, 64; then (late) warp 1 barrier.sync 1;     explicit first, omitted second
//   ord_oe  warp 0 barrier.sync 1; then (late) warp 1 barrier.sync 1, 64;     omitted first, explicit second
//   ord_oa  warp 0 barrier.sync 1; then (late) warp 1 barrier.arrive 1, 64;   omitted sync first, explicit arrive second
//   ord_ao  warp 1 barrier.arrive 1, 64; then (late) warp 0 barrier.sync 1;   explicit arrive first, omitted sync second
//           (ord_oa and ord_ao end each round at barrier.sync 2, 64)
//   seq     separate phases of one barrier: both warps barrier.sync 1, 64; then both barrier.sync 1;
//   seq4    128 threads: all four warps barrier.sync 1; then warps 0-1 barrier.sync 1, 64; then all barrier.sync 3, 128
//           (the central kernels' pattern: bar.sync 0 by the CTA, bar.sync 0, 128 by part of it, in other phases)
// Output, one line per row: done (rounds completed, summed over CTAs), ret, resc, lost, reads_o, stale_o, reads_e,
// stale_e, newer (loads seeing a later round), omit_first, timed (rounds with both clocks).
// Usage: test [LAUNCHES [ROW]]: every rescue and km row (ROW a substring filter); lit_ and hang_ rows run only when ROW
// names one exactly, as one launch. "test sanity": a vector add (GPU health). "test jit PTX [CUBIN]": the driver's JIT on
// PTX, printing its error log, writing the cubin if it compiles.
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
#define LATE_CYC 20000        // ko rows: the later warp's head start for the other
#define SPIN_IT (1u << 14)   // the held warp's polls for warp 0's return before it rescues (each a shared load, tens of cycles)
#define LOST_IT (1u << 22)   // its polls after a rescue

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); fflush(stdout); std::exit(2); } } while (0)

enum { V_MIX, V_MIXBAR, V_MIX3, V_MIX3O, V_BOTH, V_BOTH3, V_LONE, V_CNT };
enum { M_SO, M_AO, M_AOBAR, M_NOBAR, M_LATE };

struct Res { unsigned long long done, ret, resc, lost, reads_o, stale_o, reads_e, stale_e, newer, omit_first, timed; };
struct P { unsigned* g; Res* res; unsigned rounds, seed; };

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

// warp 0's barrier-1 line
template <int V> __device__ __forceinline__ void line0() {
  if constexpr (V == V_MIX) asm volatile("barrier.arrive 1, 64;\n\tbarrier.sync 1;" ::: "memory");
  else if constexpr (V == V_MIXBAR) asm volatile("bar.arrive 1, 64;\n\tbar.sync 1;" ::: "memory");
  else if constexpr (V == V_MIX3 || V == V_MIX3O) asm volatile("barrier.arrive 1, 96;\n\tbarrier.sync 1;" ::: "memory");
  else if constexpr (V == V_BOTH) asm volatile("barrier.arrive 1, 64;\n\tbarrier.sync 1, 64;" ::: "memory");
  else if constexpr (V == V_BOTH3) asm volatile("barrier.arrive 1, 96;\n\tbarrier.sync 1, 96;" ::: "memory");
  else asm volatile("barrier.sync 1;" ::: "memory");   // V_LONE, V_CNT
}
// warp 1's in three-warp rows
template <int V> __device__ __forceinline__ void line1() {
  if constexpr (V == V_MIX3 || V == V_BOTH3) asm volatile("barrier.sync 1, 96;" ::: "memory");
  else asm volatile("barrier.sync 1;" ::: "memory");   // V_MIX3O, V_CNT
}
// the held warp's rescue
template <int V> __device__ __forceinline__ void rescue() {
  if constexpr (V == V_MIXBAR) asm volatile("bar.sync 1;" ::: "memory");
  else if constexpr (V == V_BOTH) asm volatile("barrier.sync 1, 64;" ::: "memory");
  else if constexpr (V == V_BOTH3) asm volatile("barrier.sync 1, 96;" ::: "memory");
  else asm volatile("barrier.sync 1;" ::: "memory");
}

template <int V, int W, int LIT>
__global__ void __launch_bounds__(32 * W) kq(P p) {
  __shared__ unsigned flag;
  const unsigned tid = threadIdx.x, w = tid >> 5, lane = tid & 31, cta = blockIdx.x, n = blockDim.x, nw = n >> 5;
  const unsigned H = W - 1;   // the held warp; absent when the launch has fewer warps (cnt at 64 threads)
  if (tid == 0) flag = 0;
  __syncthreads();
  unsigned long long ret = 0, resc = 0, lost = 0;
  for (unsigned k = 1; k <= p.rounds; ++k) {
    const unsigned h = mix32(k ^ (cta << 12) ^ p.seed);
    if (w == h % nw) spin((h >> 8) & 1023);
    if (w == 0) {
      line0<V>();
      if (lane == 0) stv(&flag, k);
    } else if (w == H) {
      if constexpr (!LIT) {
        unsigned it = 0;
        bool seen;
        while (!(seen = ldv(&flag) == k) && ++it < SPIN_IT) { }
        if (seen) ret++;
        else {
          __syncwarp();
          rescue<V>();
          resc++;
          it = 0;
          while (!(seen = ldv(&flag) == k) && ++it < LOST_IT) { }
          lost += !seen;
        }
      }
    } else {
      if constexpr (W == 3) line1<V>();   // two-warp kernels have no warp 1 line
    }
    asm volatile("barrier.sync 2, %0;" :: "r"(n) : "memory");
  }
  if (lane == 0 && w == 0) atomicAdd(&p.res->done, (unsigned long long)p.rounds);
  if (lane == 0 && w == H) { atomicAdd(&p.res->ret, ret); atomicAdd(&p.res->resc, resc); atomicAdd(&p.res->lost, lost); }
}

// two warps exchanging words across barrier 1; SP: shared words, else the CTA's own global words
template <int V, int SP>
__global__ void __launch_bounds__(64) km(P p) {
  __shared__ unsigned sh[2 * 64];
  __shared__ long long clk[2][2];
  const unsigned tid = threadIdx.x, w = tid >> 5, lane = tid & 31, cta = blockIdx.x;
  unsigned* buf = SP ? sh : p.g + (size_t)cta * 2 * 64;   // the global words are zeroed before each launch
  sh[tid] = 0; sh[64 + tid] = 0;
  __syncthreads();
  unsigned long long ro = 0, so = 0, re = 0, se = 0, nw = 0, of = 0, tm = 0;
  const unsigned rl = (lane + 1) & 31;
  for (unsigned k = 1; k <= p.rounds; ++k) {
    const unsigned h = mix32(k ^ (cta << 12) ^ p.seed);
    if (w == (h & 1)) spin((h >> 8) & 1023);
    const unsigned o = (h >> 1) & 1;   // so: the omitted-count warp; ao: the consumer (whose line omits the count)
    const unsigned b = k & 1;
    unsigned* mine = buf + b * 64 + tid;
    const unsigned* theirs = buf + b * 64 + (w ^ 1) * 32 + rl;
    unsigned v = k;
    const bool omitw = w == o;
    if constexpr (V == M_SO || V == M_NOBAR) {
      if constexpr (SP) asm volatile("st.shared.u32 [%0], %1;" :: "r"((unsigned)__cvta_generic_to_shared(mine)), "r"(k) : "memory");
      else asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(mine)), "r"(k) : "memory");
      if (lane == 0) clk[b][w] = clock64();
      if constexpr (V == M_SO) {
        if (omitw) asm volatile("barrier.sync 1;" ::: "memory");
        else asm volatile("barrier.sync 1, 64;" ::: "memory");
      }
      if constexpr (SP) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(v) : "r"((unsigned)__cvta_generic_to_shared(theirs)) : "memory");
      else asm volatile("ld.global.u32 %0, [%1];" : "=r"(v) : "l"(__cvta_generic_to_global(theirs)) : "memory");
      if (omitw) { ro++; so += v != k; } else { re++; se += v != k; }
      nw += v > k;
      if (V == M_SO && lane == 0 && omitw) { tm++; of += clk[b][w] < clk[b][w ^ 1]; }
    } else {   // M_AO, M_AOBAR, M_LATE: warp o consumes, the other produces
      if (!omitw) {
        if constexpr (V != M_LATE) {
          if constexpr (SP) asm volatile("st.shared.u32 [%0], %1;" :: "r"((unsigned)__cvta_generic_to_shared(mine)), "r"(k) : "memory");
          else asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(mine)), "r"(k) : "memory");
        }
        if (lane == 0) clk[b][w] = clock64();
        if constexpr (V == M_AOBAR) asm volatile("bar.arrive 1, 64;" ::: "memory");
        else asm volatile("barrier.arrive 1, 64;" ::: "memory");
        if constexpr (V == M_LATE) {
          spin(2000);
          if constexpr (SP) asm volatile("st.shared.u32 [%0], %1;" :: "r"((unsigned)__cvta_generic_to_shared(mine)), "r"(k) : "memory");
          else asm volatile("st.global.u32 [%0], %1;" :: "l"(__cvta_generic_to_global(mine)), "r"(k) : "memory");
        }
      } else {
        if (lane == 0) clk[b][w] = clock64();
        if constexpr (V == M_AOBAR) asm volatile("bar.sync 1;" ::: "memory");
        else asm volatile("barrier.sync 1;" ::: "memory");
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

enum { O_EO, O_OE, O_OA, O_AO, S_SEQ, S_SEQ4 };
template <int V, int W>
__global__ void __launch_bounds__(32 * W) ko(P p) {
  const unsigned w = threadIdx.x >> 5;
#pragma unroll 1
  for (unsigned k = 1; k <= p.rounds; ++k) {
    if constexpr (V == O_EO) {
      if (w == 0) asm volatile("barrier.sync 1, 64;" ::: "memory");
      else { spin(LATE_CYC); asm volatile("barrier.sync 1;" ::: "memory"); }
    } else if constexpr (V == O_OE) {
      if (w == 0) asm volatile("barrier.sync 1;" ::: "memory");
      else { spin(LATE_CYC); asm volatile("barrier.sync 1, 64;" ::: "memory"); }
    } else if constexpr (V == O_OA) {
      if (w == 0) asm volatile("barrier.sync 1;" ::: "memory");
      else { spin(LATE_CYC); asm volatile("barrier.arrive 1, 64;" ::: "memory"); }
      asm volatile("barrier.sync 2, 64;" ::: "memory");
    } else if constexpr (V == O_AO) {
      if (w == 1) asm volatile("barrier.arrive 1, 64;" ::: "memory");
      else { spin(LATE_CYC); asm volatile("barrier.sync 1;" ::: "memory"); }
      asm volatile("barrier.sync 2, 64;" ::: "memory");
    } else if constexpr (V == S_SEQ) {
      asm volatile("barrier.sync 1, 64;" ::: "memory");
      asm volatile("barrier.sync 1;" ::: "memory");
    } else {
      asm volatile("barrier.sync 1;" ::: "memory");
      if (w < 2) asm volatile("barrier.sync 1, 64;" ::: "memory");
      asm volatile("barrier.sync 3, 128;" ::: "memory");
    }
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

// the driver's JIT on a PTX file: its error log, or the cubin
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
  CUresult r = cuLinkAddData(ls, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(), "probe.ptx", 0, nullptr, nullptr);
  void* cubin = nullptr; size_t sz = 0;
  if (r == CUDA_SUCCESS) r = cuLinkComplete(ls, &cubin, &sz);
  const char* s = nullptr; cuGetErrorName(r, &s);
  printf("jit %s\nerror log: %s\ninfo log: %s\n", s ? s : "?", log, info);
  if (r == CUDA_SUCCESS && cubinf) { FILE* q = fopen(cubinf, "wb"); fwrite(cubin, 1, sz, q); fclose(q); printf("cubin %zu bytes\n", sz); }
  cuLinkDestroy(ls);
  return r == CUDA_SUCCESS ? 0 : 1;
}

struct Row { const char* name; void (*k)(P); int threads, per_sm; bool lit; int ctas; };
#define RQ(nm, V, W, T) Row{nm, kq<V, W, 0>, T, 16, false, 0}
#define RM(nm, V) Row{nm "_g", km<V, 0>, 64, 16, false, 0}, Row{nm "_s", km<V, 1>, 64, 16, false, 0}
#define RO(nm, V, W) Row{nm, ko<V, W>, 32 * W, 16, false, 0}
static const Row rows[] = {
  RQ("q_mix_w2", V_MIX, 2, 64), RQ("q_mixbar_w2", V_MIXBAR, 2, 64),
  RQ("q_mix3_w3", V_MIX3, 3, 96), RQ("q_mix3o_w3", V_MIX3O, 3, 96),
  RQ("cal_both_w2", V_BOTH, 2, 64), RQ("cal_both3_w3", V_BOTH3, 3, 96), RQ("cal_lone_w2", V_LONE, 2, 64),
  RQ("cnt_n64", V_CNT, 3, 64), RQ("cnt_n96", V_CNT, 3, 96),
  RM("m_so_w2", M_SO), RM("m_ao_w2", M_AO), RM("m_aobar_w2", M_AOBAR),
  RM("cal_nobar_w2", M_NOBAR), RM("cal_late_w2", M_LATE),
  RO("ord_eo_w2", O_EO, 2), RO("ord_oe_w2", O_OE, 2), RO("ord_oa_w2", O_OA, 2), RO("ord_ao_w2", O_AO, 2),
  RO("seq_w2", S_SEQ, 2), RO("seq4_w4", S_SEQ4, 4),
  // literal rows: one launch each of LIT_ROUNDS rounds, run last (lit_ may hang; hang_lone must)
  Row{"lit_both_w2", kq<V_BOTH, 2, 1>, 64, 16, true, 0},
  Row{"lit_mix_w2", kq<V_MIX, 2, 1>, 64, 16, true, 0},
  Row{"lit_mix3_w3", kq<V_MIX3, 3, 1>, 96, 16, true, 0},
  Row{"hang_lone_w2", kq<V_LONE, 2, 1>, 64, 16, true, 1},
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
    if (r.lit ? !(F && !strcmp(F, r.name)) : (F && !strstr(r.name, F))) continue;
    const int ctas = r.ctas ? r.ctas : sms * r.per_sm;
    const int launches = r.lit ? 1 : L;
    const unsigned rounds = r.ctas ? 4 : r.lit ? LIT_ROUNDS : ROUNDS;
    CK(cudaMemset(res, 0, sizeof(Res)));
    for (int l = 0; l < launches; ++l) {
      CK(cudaMemset(g, 0, (size_t)ctas * 2 * 64 * 4));
      P p{g, res, rounds, 0x9E3779B9u * (unsigned)(l + 1)};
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
          printf("row %s ERROR launch=%d %s: %s\n", r.name, l, cudaGetErrorName(e), cudaGetErrorString(e)); fflush(stdout);
          std::exit(2);
        }
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > wd) {
          printf("row %s HANG launch=%d ctas=%d threads=%d (no completion in %.0f s)\n", r.name, l, ctas, r.threads, wd); fflush(stdout);
          _exit(3);
        }
        std::this_thread::sleep_for(std::chrono::microseconds(200));
      }
      CK(cudaEventDestroy(ev));
    }
    Res h; CK(cudaMemcpy(&h, res, sizeof(Res), cudaMemcpyDeviceToHost));
    const unsigned long long want = (unsigned long long)rounds * ctas * launches;
    printf("row %s launches=%d ctas=%d threads=%d done=%llu/%llu ret=%llu resc=%llu lost=%llu reads_o=%llu stale_o=%llu "
           "reads_e=%llu stale_e=%llu newer=%llu omit_first=%llu timed=%llu\n", r.name, launches, ctas, r.threads, h.done,
           want, h.ret, h.resc, h.lost, h.reads_o, h.stale_o, h.reads_e, h.stale_e, h.newer, h.omit_first, h.timed);
    fflush(stdout);
  }
  return 0;
}
