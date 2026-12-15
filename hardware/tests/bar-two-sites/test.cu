// T1506: one aligned CTA barrier reached from two lines of the program by different warps.
// PTX: "all threads in CTA will execute the same barrier{.cta} instruction" (S:26734-26737) against "Different warps may
// execute different forms of the barrier{.cta} instruction" (S:26739-26746); bar.sync is barrier.sync.aligned
// (S:26755-26757). Litmus: collectives/aligned-bar-sync-two-warps-two-sites-undefined, cta-branched-aligned-bar-sync-two-sites.
//
// W warps per CTA, ROUNDS rounds per launch. Round k (from 1): one warp chosen per round and CTA (a hash) first spins
// 0-1,023 cycles, so the order in which the lines are reached changes from round to round; then every thread stores k to
// its word of buffer k&1 (global: the CTA's own lines; shared: the CTA's array), reaches its warp's line (sitef below),
// passes the barrier and loads another thread's word of the same buffer (another lane's, of warp rw), which must be k.
// Two buffers and one barrier per round suffice: a buffer is rewritten two rounds later, after every reader of it has
// reached the next round's barrier. Each line has its own code before and after it (body.inc), so ptxas cannot merge the
// two lines without changing that code: audit.py lists each kernel's barrier instructions in the SASS.
//
// Shapes (body.inc): onesite (one line, the defined baseline), diamond (if/else, a bar.sync 0 in each arm), far (the two
// lines apart in the code: 64 instructions follow line A's load, 64 precede line B in the PTX; ptxas sinks line B's
// chain below its barrier, leaving the two barriers about 72 SASS instructions apart), call (line B in a noinline function), guarded (@p bar.sync 0; @!p bar.sync 0, the
// litmus shape), guardedx (the same, with different guarded code after each), spell (bar.sync 0 against
// barrier.cta.sync.aligned 0), spellna (bar.sync 0 against non-aligned barrier.sync 0), arrive (producers store and
// bar.arrive 0, N, consumers bar.sync 0, N and load; then bar.sync 1, N against bar.arrive 1, N for the way back; odd
// rounds use barriers 2 and 3, since roles change between rounds),
// counted (warps 0-1 at bar.sync 1, 64 on two lines, the other warps at bar.sync 2, N-64 on two other lines), popc
// (bar.red.popc.u32 on two lines: every thread's result must be the CTA's count, host-computed per round).
// Calibrations: nobar (the diamond with no barrier: loads must be stale; it fires mostly from warps drifting whole rounds
// apart), late (line B's warps store after their barrier: loads of their words must often be stale, the window a store
// still unperformed at the barrier would open), popcneg (line B reduces !q: the count must be wrong unless half of line
// B's predicates are true, so in about 86% (w2) and 93% (w8) of checks), hang_watchdog (warp 1 spins forever on a word
// nobody writes while warp 0 waits at bar.sync 0: a sure hang, which shows the watchdog and the GPU's recovery), hang_* (lanes 0-15 and 16-31 of warp 0 at the two lines: hangs or faults per collectives-aligned.md:5;
// run alone, last, one launch, under the host watchdog; diamond and guarded compile to a predicated pair of barriers,
// far to one barrier in each branch arm).
// Site assignment: _w<W> rows put warp w at line (w + k) & 1 (half the warps at each line, every warp at both lines
// over the rounds); _one rows put warp k % W alone at line B (diamond, guarded, popc, nobar; in arrive it is the
// single producer).
//
// Output, one line per row: done (rounds completed, summed over CTAs: ROUNDS x CTAs x launches when every launch
// completed), reads, reads_cross (the read word's warp at the other line), stale (loads not seeing k), stale_cross,
// newer (loads seeing a later round), asm_stale (the arms' own count, must equal stale), popc_checks, popc_bad.
// Usage: test [LAUNCHES [ROWFILTER]]; ROWFILTER is a substring; hang_* rows run only when ROWFILTER names one exactly.
// "test sanity" runs a vector add (GPU health after a hang row).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <chrono>
#include <thread>
#include <unistd.h>
#include <cuda_runtime.h>

#ifndef ROUNDS
#define ROUNDS 2048
#endif
#define WATCHDOG_S 20.0

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); fflush(stdout); std::exit(2); } } while (0)

enum { V_ONESITE, V_DIAMOND, V_FAR, V_CALL, V_GUARDED, V_GUARDEDX, V_SPELL, V_SPELLNA, V_ARRIVE, V_COUNTED, V_POPC,
       V_POPCNEG, V_NOBAR, V_LATE };

struct Res { unsigned long long done, reads, reads_cross, stale, stale_cross, newer, asm_stale, pc_checks, pc_bad, aux; };
struct P { unsigned* g; const unsigned* expect; Res* res; unsigned rounds, seed; };

__host__ __device__ __forceinline__ unsigned mix32(unsigned x) {
  x ^= x >> 16; x *= 0x7feb352dU; x ^= x >> 15; x *= 0x846ca68bU; x ^= x >> 16; return x;
}
__host__ __device__ __forceinline__ unsigned qf(unsigned t, unsigned k) { return mix32(t * 0x9E3779B1u + k * 0x85EBCA77u + 0x1234567u) >> 31; }

#define SPC "global"
namespace sg {
#include "body.inc"
}
#undef SPC
#define SPC "shared"
namespace ss {
#include "body.inc"
}
#undef SPC

// the line warp w (lane l) takes in round k: SPLIT 0 half the warps at each line, 1 warp k % W alone at line B, 2 warp
// 0's lanes split across the lines (the hang calibration); counted: the same within each group
template <int W, int SPLIT>
__device__ __forceinline__ unsigned sitef(unsigned w, unsigned l, unsigned k) {
  if constexpr (SPLIT == 0) return (w + k) & 1u;
  else if constexpr (SPLIT == 1) return w == (k % W) ? 1u : 0u;
  else return w == 0 ? (l >= 16 ? 1u : 0u) : 0u;
}

template <int V, int W, int SPLIT, int SP>
__global__ void __launch_bounds__(32 * W) kbar(P p) {
  extern __shared__ __align__(128) unsigned sh[];
  constexpr unsigned N = 32 * W;
  const unsigned tid = threadIdx.x, w = tid >> 5, lane = tid & 31, cta = blockIdx.x;
  unsigned long long base;
  if constexpr (SP) {
    sh[tid] = 0; sh[N + tid] = 0;
    base = (unsigned long long)__cvta_generic_to_shared(sh);
  } else {
    base = (unsigned long long)__cvta_generic_to_global(p.g + (size_t)cta * 2 * N);   // zeroed before each launch
  }
  __syncthreads();
  unsigned sA = 0, sB = 0, aux = 0, reads = 0, rc = 0, stale = 0, sc = 0, newer = 0, pcc = 0, pcb = 0;
  const unsigned rl = (lane + 1) & 31;   // the lane whose word this thread reads
  for (unsigned k = 1; k <= p.rounds; ++k) {
    const unsigned h = mix32(k ^ (cta << 12) ^ p.seed);
    if (w == h % W) {   // this round's late warp
      const long long t0 = clock64(), d = (h >> 8) & 1023;
      while (clock64() - t0 < d) { }
    }
    unsigned site = sitef<W, SPLIT>(w, lane, k), rw, rsite, grp = 0;
    bool reader = true;
    if constexpr (V == V_ARRIVE) {
      const unsigned prod = SPLIT == 1 ? 1u : 0u;   // the producers' line in sitef's terms
      reader = site != prod;
      rw = SPLIT == 1 ? k % W : (w + 1 + 2 * (lane % (W / 2))) % W;
      rsite = sitef<W, SPLIT>(rw, rl, k);
      site = reader ? 1u : 0u;   // body.inc: line A (0) producers, line B (1) consumers
      rsite = rsite == prod ? 0u : 1u;
    } else if constexpr (V == V_COUNTED) {
      grp = w >= 2;
      rw = grp ? 2 + ((w - 2 + 1 + lane) % (W - 2)) : (w ^ 1u);
      rsite = sitef<W, 0>(rw, rl, k);
    } else {
      rw = (w + 1 + lane) % W;
      rsite = sitef<W, SPLIT>(rw, rl, k);
    }
    const unsigned b = k & 1;
    const unsigned long long wa = base + 4ull * (b * N + tid), ra = base + 4ull * (b * N + rw * 32 + rl);
    const unsigned q = qf(tid, k);
    unsigned v = k, pc = 0;
    if constexpr (SP) ss::round_<V, N>(k, site, grp, q, wa, ra, v, sA, sB, pc, aux);
    else sg::round_<V, N>(k, site, grp, q, wa, ra, v, sA, sB, pc, aux);
    if (reader) {
      const bool cross = rsite != site;
      reads++; rc += cross;
      if (v != k) { stale++; sc += cross; newer += v > k; }
    }
    if constexpr (V == V_POPC || V == V_POPCNEG) { pcc++; pcb += pc != p.expect[k]; }
  }
  atomicAdd(&p.res->reads, (unsigned long long)reads);
  atomicAdd(&p.res->reads_cross, (unsigned long long)rc);
  atomicAdd(&p.res->stale, (unsigned long long)stale);
  atomicAdd(&p.res->stale_cross, (unsigned long long)sc);
  atomicAdd(&p.res->newer, (unsigned long long)newer);
  atomicAdd(&p.res->asm_stale, (unsigned long long)(sA + sB));
  atomicAdd(&p.res->pc_checks, (unsigned long long)pcc);
  atomicAdd(&p.res->pc_bad, (unsigned long long)pcb);
  atomicAdd(&p.res->aux, (unsigned long long)(aux & 1));
  if (tid == 0) atomicAdd(&p.res->done, (unsigned long long)p.rounds);
}

// the watchdog's calibration: warp 0 waits at bar.sync 0, warp 1 spins forever on a word nobody writes
__global__ void khang(P p) {
  if (threadIdx.x < 32) {
    asm volatile("bar.sync 0;" ::: "memory");
  } else {
    unsigned x;
    do { asm volatile("ld.volatile.global.u32 %0, [%1];" : "=r"(x) : "l"(__cvta_generic_to_global(p.g)) : "memory"); } while (x == 0);
  }
  if (threadIdx.x == 0) atomicAdd(&p.res->done, 1ull);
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

struct Row { const char* name; void (*k)(P); int W; bool hang; };
#define R(nm, V, W, SPLIT, SP) Row{nm, kbar<V, W, SPLIT, SP>, W, false}
#define RG(nm, V, W, SPLIT) R(nm "_g", V, W, SPLIT, 0), R(nm "_s", V, W, SPLIT, 1)
static const Row rows[] = {
  RG("onesite_w2", V_ONESITE, 2, 0), RG("onesite_w8", V_ONESITE, 8, 0),
  RG("diamond_w2", V_DIAMOND, 2, 0), RG("diamond_w8", V_DIAMOND, 8, 0), RG("diamond_w8_one", V_DIAMOND, 8, 1),
  RG("far_w2", V_FAR, 2, 0), RG("far_w8", V_FAR, 8, 0),
  RG("call_w2", V_CALL, 2, 0), RG("call_w8", V_CALL, 8, 0),
  RG("guarded_w2", V_GUARDED, 2, 0), RG("guarded_w8", V_GUARDED, 8, 0), RG("guarded_w8_one", V_GUARDED, 8, 1),
  RG("guardedx_w2", V_GUARDEDX, 2, 0), RG("guardedx_w8", V_GUARDEDX, 8, 0),
  RG("spell_w2", V_SPELL, 2, 0), RG("spell_w8", V_SPELL, 8, 0),
  RG("spellna_w2", V_SPELLNA, 2, 0), RG("spellna_w8", V_SPELLNA, 8, 0),
  RG("arrive_w2", V_ARRIVE, 2, 0), RG("arrive_w8", V_ARRIVE, 8, 0), RG("arrive_w8_one", V_ARRIVE, 8, 1),
  RG("counted_w4", V_COUNTED, 4, 0), RG("counted_w8", V_COUNTED, 8, 0),
  RG("popc_w2", V_POPC, 2, 0), RG("popc_w8", V_POPC, 8, 0), RG("popc_w8_one", V_POPC, 8, 1),
  RG("cal_popcneg_w2", V_POPCNEG, 2, 0), RG("cal_popcneg_w8", V_POPCNEG, 8, 0),
  RG("cal_nobar_w2", V_NOBAR, 2, 0), RG("cal_nobar_w8", V_NOBAR, 8, 0), RG("cal_nobar_w8_one", V_NOBAR, 8, 1),
  RG("cal_late_w2", V_LATE, 2, 0), RG("cal_late_w8", V_LATE, 8, 0),
  Row{"hang_watchdog_w2_s", khang, 2, true},
  Row{"hang_lanes_diamond_w2_s", kbar<V_DIAMOND, 2, 2, 1>, 2, true},
  Row{"hang_lanes_guarded_w2_s", kbar<V_GUARDED, 2, 2, 1>, 2, true},
  Row{"hang_lanes_far_w2_s", kbar<V_FAR, 2, 2, 1>, 2, true},
};

int main(int argc, char** argv) {
  if (argc > 1 && !strcmp(argv[1], "sanity")) return sanity();
  const int L = argc > 1 ? atoi(argv[1]) : 32;
  const char* F = argc > 2 ? argv[2] : nullptr;
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device name=\"%s\" cc=%d.%d sms=%d driver=%d rounds=%d launches=%d\n", prop.name, prop.major, prop.minor,
         prop.multiProcessorCount, drv, ROUNDS, L);
  for (const Row& r : rows) CK(cudaFuncSetAttribute(r.k, cudaFuncAttributeMaxDynamicSharedMemorySize, 8192));   // load every kernel first
  const int sms = prop.multiProcessorCount;
  unsigned* g; CK(cudaMalloc(&g, (size_t)sms * 16 * 2 * 256 * 4));
  Res* res; CK(cudaMalloc(&res, sizeof(Res)));
  unsigned* expect; CK(cudaMalloc(&expect, (ROUNDS + 1) * 4));
  std::vector<unsigned> he(ROUNDS + 1);
  for (const Row& r : rows) {
    if (r.hang ? !(F && !strcmp(F, r.name)) : (F && !strstr(r.name, F))) continue;
    const unsigned N = 32 * r.W;
    for (unsigned k = 0; k <= ROUNDS; ++k) { unsigned s = 0; for (unsigned t = 0; t < N; ++t) s += qf(t, k); he[k] = s; }
    CK(cudaMemcpy(expect, he.data(), (ROUNDS + 1) * 4, cudaMemcpyHostToDevice));
    const int ctas = r.hang ? 1 : sms * (r.W == 2 ? 16 : r.W == 4 ? 8 : 4);
    const int launches = r.hang ? 1 : L;
    const unsigned rounds = r.hang ? 4 : ROUNDS;
    CK(cudaMemset(res, 0, sizeof(Res)));
    for (int l = 0; l < launches; ++l) {
      CK(cudaMemset(g, 0, (size_t)ctas * 2 * N * 4));
      P p{g, expect, res, rounds, 0x9E3779B9u * (unsigned)(l + 1)};
      cudaEvent_t ev; CK(cudaEventCreate(&ev));
      r.k<<<ctas, N, 2 * N * 4>>>(p);
      CK(cudaGetLastError());
      CK(cudaEventRecord(ev));
      auto t0 = std::chrono::steady_clock::now();
      for (;;) {
        cudaError_t e = cudaEventQuery(ev);
        if (e == cudaSuccess) break;
        if (e != cudaErrorNotReady) {
          printf("row %s ERROR launch=%d %s: %s\n", r.name, l, cudaGetErrorName(e), cudaGetErrorString(e)); fflush(stdout);
          std::exit(2);
        }
        const double wd = r.hang ? 10.0 : WATCHDOG_S;
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > wd) {
          printf("row %s HANG launch=%d (no completion in %.0f s)\n", r.name, l, wd); fflush(stdout);
          _exit(3);
        }
        std::this_thread::sleep_for(std::chrono::microseconds(200));
      }
      CK(cudaEventDestroy(ev));
    }
    Res h; CK(cudaMemcpy(&h, res, sizeof(Res), cudaMemcpyDeviceToHost));
    const unsigned long long want = (unsigned long long)rounds * ctas * launches;
    printf("row %s launches=%d ctas=%d threads=%u done=%llu/%llu reads=%llu reads_cross=%llu stale=%llu stale_cross=%llu "
           "newer=%llu asm_stale=%llu popc_checks=%llu popc_bad=%llu\n", r.name, launches, ctas, N, h.done, want, h.reads,
           h.reads_cross, h.stale, h.stale_cross, h.newer, h.asm_stale, h.pc_checks, h.pc_bad);
    fflush(stdout);
  }
  return 0;
}
