// completion-carry (HWX2, T1461): does a later asynchronous completion carry the issuer's earlier observed fill to a
// reader that acquires only the later completion? P1 of CRITO3 (must-fix 1): read twin of the refill tests T371,
// T968, T406, T1443, whose hop held a later write behind an observed fill.
//
// One trial t (every barrier count one; each trial completes one phase of FULL, EMPTY and ACK, so parity t & 1):
//   W (rank 0, warp 0 lane 0) issues the fill: a relaxed arrive.expect_tx of 65536 on FULL, then four 16 KiB
//     cp.async.bulk copies from a cold global source into the stage (rank 0's shared memory) completing on FULL; then
//     the row's hop to EMPTY (rank 0's in `l_` rows, rank R's in `x_` rows) and its FULL wait; then W waits on ACK.
//   R (local rows: rank 0 warp 1; remote rows: rank R warp 0; all 32 lanes) waits on EMPTY, then reads the whole stage
//     tail first (128-bit loads, `ld.shared` locally, `ld.shared::cluster` remotely) and counts per word: fresh (trial
//     t's source word), stale (trial t-1's word, the bytes before the fill) or other. Then lane 0 writes its clock and
//     the trial's stale count to rank 0, fences the proxy and arrives release on ACK, so W refills only after R's reads
//     returned (the counts use every loaded value before the arrive).
// Rows (W's program, R's wait):
//   q_copy    W: FULL acquire wait; relaxed arrive.expect_tx 16 on EMPTY; 16-byte bulk copy into the pad completing on
//             EMPTY (P1).                                                           R: acquire.
//   q_commit  W: FULL acquire wait; an empty tcgen05.commit arriving on EMPTY (remote: multicast to rank R only).  R: acquire.
//   q_arrive  W: FULL acquire wait; plain relaxed arrive on EMPTY (PTX gives no order: is a stale read possible at all?).
//   c_release W: FULL acquire wait; release arrive on EMPTY (PTX grants fill -> read: control).                  R: acquire.
//   k_copy    as q_copy with W's hop issued before its FULL wait (the fill's completion off the chain's head: calibration).
//   k_commit  as q_commit, likewise.          k_arrive  as q_arrive, likewise.
//   r_relaxed W as q_copy; R waits relaxed (no acquire anywhere). Locally the same SASS as q_copy (an .acquire.cta wait
//             adds nothing on sm_103a); remotely it lacks only the acquire's CCTL.IVALL, which DSMEM loads do not use.
//   r_early   W as q_copy; R reads before waiting on EMPTY, mostly before the fill issues (detector check, no window).
// Scope: local rows .cta, remote rows .cluster (W's FULL wait, its arrives on EMPTY, R's wait).
// Flood: 0 none; 1 warps 2..7 of rank 0 stream ld.global.cg over a 512 MiB buffer (T1150's lever: the fill's DRAM
// reads compete); 2 warps 2..7 of R's CTA store to rank 0's far shared region (st.shared, or st.shared::cluster in
// remote rows: T370's flood on R's path).
//   k_copy_d, k_arrive_d, k_commit_d as k_copy, k_arrive, k_commit with R spinning a per-trial delay in [0, 4096) cycles after its wait:
//             trials read after W saw FULL, with no chain from W's observation to R, populate gap >= 0.
// Timing: W's stamp at its FULL wait's return, R's just before its first load (the SM clock in local rows, cycles;
// %globaltimer in remote rows, ns, comparable across SMs at its resolution); gap = R - W, binned (< -1024, [-1024, 0), [0, 1024), >= 1024 units) with the trials having a stale word in each bin. In
// q_ and c_ rows the gap must be positive; in k_ rows a stale trial at gap >= 0 would be a read after W observed the
// fill complete that still saw the old bytes.
// Waits are unbounded (a CTA may not exit with copies pending, T1119); a wait past 2^20 polls is counted (`long`).
// Rows are template instantiations: no runtime switch before an mbarrier probe (failure mode 5).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#define LIMIT "1048576"
#define STAGE_BYTES 65536u
#define PAD_OFF 65536u
#define BARS_OFF 67584u   // FULL +0, EMPTY +8, ACK +16, stop +24, R's clock +32, R's stale count +40, TMEM slot +48
#define FAR_OFF 98304u
#define SRC_BYTES (2ull << 30)

enum { QCOPY = 0, QCOMMIT, QARRIVE, CRELEASE, KCOPY, KCOMMIT, KARRIVE, RRELAXED, REARLY, KCOPYD, KARRIVED, KCOMMITD };
static const char* ROWNAMES[] = {"q_copy", "q_commit", "q_arrive", "c_release", "k_copy", "k_commit", "k_arrive", "r_relaxed", "r_early", "k_copy_d", "k_arrive_d", "k_commit_d"};

__device__ __forceinline__ unsigned saddr(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) {
  unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(x) : "r"(a), "r"(r)); return x;
}
__device__ __forceinline__ unsigned crank() { unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned smid() { unsigned r; asm volatile("mov.u32 %0, %%smid;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned long long clk() { unsigned long long c; asm volatile("mov.u64 %0, %%clock64;" : "=l"(c) :: "memory"); return c; }
__device__ __forceinline__ unsigned long long gtime() { unsigned long long c; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(c) :: "memory"); return c; }
// The gap's stamps: the SM clock in one CTA, the global timer (ns, comparable across SMs) in remote rows.
template <bool REMOTE> __device__ __forceinline__ unsigned long long stamp() { return REMOTE ? gtime() : clk(); }

// Unbounded parity wait at [base + off]; returns 1 if it took more than LIMIT polls.
#define WAITX(res, base, off, par, semsc)                                                           \
  asm volatile("{\n\t.reg .pred q;\n\t.reg .u32 n;\n\tmov.u32 n, 0;\n\t"                            \
               "LW:\n\tmbarrier.try_wait.parity." semsc ".shared::cta.b64 q, [%1+" off "], %2;\n\t" \
               "@q bra LD;\n\tadd.u32 n, n, 1;\n\tbra LW;\n\t"                                       \
               "LD:\n\tsetp.gt.u32 q, n, " LIMIT ";\n\tselp.u32 %0, 1, 0, q;\n\t}"                  \
               : "=r"(res) : "r"(base), "r"(par) : "memory")

#define WAIT_FULL(REMOTE, r, b, par)  do { if (REMOTE) WAITX(r, b, "0", par, "acquire.cluster"); else WAITX(r, b, "0", par, "acquire.cta"); } while (0)
#define WAIT_EMPTY(REMOTE, ACQ, r, b, par)                                                           \
  do { if (REMOTE) { if (ACQ) WAITX(r, b, "8", par, "acquire.cluster"); else WAITX(r, b, "8", par, "relaxed.cluster"); } \
       else        { if (ACQ) WAITX(r, b, "8", par, "acquire.cta");     else WAITX(r, b, "8", par, "relaxed.cta"); } } while (0)
#define WAIT_ACK(REMOTE, r, b, par)   do { if (REMOTE) WAITX(r, b, "16", par, "acquire.cluster"); else WAITX(r, b, "16", par, "acquire.cta"); } while (0)

// W's fill: expect_tx 65536 on FULL ([bars]), four 16 KiB copies into the stage.
__device__ __forceinline__ void fill(unsigned bars, unsigned stage, unsigned long long src) {
  asm volatile("mbarrier.arrive.expect_tx.relaxed.cta.shared::cta.b64 _, [%0], 65536;\n\t"
               "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%1], [%2], 16384, [%0];\n\t"
               "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%1+16384], [%2+16384], 16384, [%0];\n\t"
               "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%1+32768], [%2+32768], 16384, [%0];\n\t"
               "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%1+49152], [%2+49152], 16384, [%0];"
               :: "r"(bars), "r"(stage), "l"(src) : "memory");
}
// W's hop to EMPTY ([eb + 8]); eb is rank 0's bars (local) or rank R's (remote, mapa'd), pad likewise.
// The multicast commit names the barrier by W's own CTA's address of the same offset (lb): PTX signals "the same offset
// as mbar in the shared memory of each destination CTA" (S:45155), as carry-hop's q_xcta did.
template <bool REMOTE, int KIND> __device__ __forceinline__ void hop(unsigned eb, unsigned lb, unsigned pad, unsigned long long src16, unsigned short mask) {
  if (KIND == QCOPY) {
    if (REMOTE) asm volatile("mbarrier.arrive.expect_tx.relaxed.cluster.shared::cluster.b64 _, [%0+8], 16;\n\t"
                             "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%1], [%2], 16, [%0+8];"
                             :: "r"(eb), "r"(pad), "l"(src16) : "memory");
    else        asm volatile("mbarrier.arrive.expect_tx.relaxed.cta.shared::cta.b64 _, [%0+8], 16;\n\t"
                             "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [%1], [%2], 16, [%0+8];"
                             :: "r"(eb), "r"(pad), "l"(src16) : "memory");
  } else if (KIND == QCOMMIT) {
    if (REMOTE) asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0+8], %1;"
                             :: "r"(lb), "h"(mask) : "memory");
    else        asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0+8];" :: "r"(eb) : "memory");
  } else if (KIND == QARRIVE) {
    if (REMOTE) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0+8];" :: "r"(eb) : "memory");
    else        asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [%0+8];" :: "r"(eb) : "memory");
  } else {  // CRELEASE
    if (REMOTE) asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0+8];" :: "r"(eb) : "memory");
    else        asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 _, [%0+8];" :: "r"(eb) : "memory");
  }
}

// R's read of the whole stage, tail first; s: stale words, f: fresh words (this lane).
template <bool REMOTE> __device__ __forceinline__ void read_count(unsigned st, unsigned cur, unsigned prev, unsigned lane, unsigned& s, unsigned& f) {
  #pragma unroll 8
  for (int k = 0; k < 128; k++) {
    const unsigned j = (4095u - ((unsigned)k * 32u + lane)) * 4u;  // first word of this lane's 16 bytes
    unsigned x0, x1, x2, x3;
    if (REMOTE) asm volatile("ld.shared::cluster.v4.u32 {%0,%1,%2,%3}, [%4];" : "=r"(x0), "=r"(x1), "=r"(x2), "=r"(x3) : "r"(st + 4u * j) : "memory");
    else        asm volatile("ld.shared.v4.u32 {%0,%1,%2,%3}, [%4];" : "=r"(x0), "=r"(x1), "=r"(x2), "=r"(x3) : "r"(st + 4u * j) : "memory");
    const unsigned c = cur + j, p = prev + j;
    f += (x0 == c) + (x1 == c + 1) + (x2 == c + 2) + (x3 == c + 3);
    s += (x0 == p) + (x1 == p + 1) + (x2 == p + 2) + (x3 == p + 3);
  }
}

template <bool REMOTE, int ROW, int FLOOD>
__global__ void __launch_bounds__(256, 1)
probe(int iters, unsigned rrank, const unsigned* __restrict__ gsrc, const unsigned* gsrc16, const unsigned* gflood, unsigned long long* out) {
  extern __shared__ __align__(1024) unsigned char smem[];
  constexpr int HOP = (ROW == KCOPY || ROW == KCOPYD || ROW == RRELAXED || ROW == REARLY) ? QCOPY : (ROW == KCOMMIT || ROW == KCOMMITD) ? QCOMMIT
                    : (ROW == KARRIVE || ROW == KARRIVED) ? QARRIVE : ROW;
  constexpr bool OFFHEAD = ROW == KCOPY || ROW == KCOMMIT || ROW == KARRIVE || ROW == KCOPYD || ROW == KARRIVED || ROW == KCOMMITD;
  constexpr bool SPREAD = ROW == KCOPYD || ROW == KARRIVED || ROW == KCOMMITD;  // R spins a per-trial delay in [0, 4096) cycles after its wait
  constexpr bool COMMIT = HOP == QCOMMIT;
  const unsigned me = crank(), warp = threadIdx.x / 32, lane = threadIdx.x % 32;
  const unsigned csize = REMOTE ? rrank + 1 : 1;
  const unsigned cid = blockIdx.x / csize;
  const unsigned stage0 = saddr(smem), pad0 = stage0 + PAD_OFF, bars0 = stage0 + BARS_OFF, far0 = stage0 + FAR_OFF;
  volatile unsigned* stop = (volatile unsigned*)(smem + BARS_OFF + 24);
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(bars0) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0+8], 1;" :: "r"(bars0) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0+16], 1;" :: "r"(bars0) : "memory");
    *stop = 0;
  }
  if (COMMIT && me == 0 && warp == 0) {
    asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 32;" :: "r"(bars0 + 48) : "memory");
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  unsigned long long* o = out + 32ull * blockIdx.x;
  if (threadIdx.x == 0) o[5] = smid();
  const unsigned rcta = REMOTE ? rrank : 0u;  // R's rank

  if (FLOOD == 1 && me == 0 && warp >= 2) {  // global-load flood in the stage CTA
    unsigned x = 0;
    const size_t region = ((size_t)blockIdx.x * 6 + (warp - 2)) % 128;  // 128 regions of 4 MiB
    unsigned long long f;
    asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(f) : "l"(gflood + region * (1u << 20)));
    unsigned k = 0;
    while (*stop == 0) {
      #pragma unroll
      for (int u = 0; u < 16; u++) {
        unsigned a0, a1, a2, a3;
        asm volatile("ld.global.cg.v4.u32 {%0,%1,%2,%3}, [%4];" : "=r"(a0), "=r"(a1), "=r"(a2), "=r"(a3) : "l"(f + (((k + u) * 512u + lane * 16u) & ((4u << 20) - 1))) : "memory");
        x ^= a0 + a1 + a2 + a3;
      }
      k += 16;
    }
    o[13] += x;
  } else if (FLOOD == 2 && me == rcta && warp >= 2) {  // shared store flood from R's CTA into the stage CTA's far region
    const unsigned far = (REMOTE ? mapa(far0, 0) : far0) + 1024u * (warp - 2) + 4u * lane;
    unsigned x = 0;
    while (*stop == 0) {
      #pragma unroll
      for (int u = 0; u < 64; u++) {
        if (REMOTE) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(far + 128u * (u & 7)), "r"(++x) : "memory");
        else        asm volatile("st.shared.u32 [%0], %1;" :: "r"(far + 128u * (u & 7)), "r"(++x) : "memory");
      }
    }
  }

  if (me == 0 && threadIdx.x == 0) {  // W
    const unsigned eb = REMOTE ? mapa(bars0, rcta) : bars0, pad = REMOTE ? mapa(pad0, rcta) : pad0;
    const unsigned short mask = (unsigned short)(1u << rcta);
    unsigned long long src16, srcb;
    asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(src16) : "l"(gsrc16));
    asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(srcb) : "l"(gsrc));
    volatile unsigned long long* rclk = (volatile unsigned long long*)(smem + BARS_OFF + 32);
    volatile unsigned* rst = (volatile unsigned*)(smem + BARS_OFF + 40);
    unsigned long long lng = 0, gn = 0, gmax = 0, bt[4] = {0, 0, 0, 0}, bf[4] = {0, 0, 0, 0};
    long long gsum = 0, gmin = 0x7fffffffffffffffll;
    for (int t = 0; t <= iters; t++) {
      const unsigned par = (unsigned)t & 1u;
      const unsigned long long src = srcb + (((unsigned long long)cid * (iters + 1) + t) * STAGE_BYTES) % SRC_BYTES;
      unsigned r = 0, a = 0;
      unsigned long long tw;
      fill(bars0, stage0, src);
      if (OFFHEAD) { hop<REMOTE, HOP>(eb, bars0, pad, src16, mask); WAIT_FULL(REMOTE, r, bars0, par); tw = stamp<REMOTE>(); }
      else         { WAIT_FULL(REMOTE, r, bars0, par); tw = stamp<REMOTE>(); hop<REMOTE, HOP>(eb, bars0, pad, src16, mask); }
      WAIT_ACK(REMOTE, a, bars0, par);
      lng += r + a;
      const long long gap = (long long)(*rclk - tw);
      const unsigned ts = *rst;
      if (t > 0) {
        gn++; gsum += gap; gmax = gap > (long long)gmax ? (unsigned long long)gap : gmax; gmin = gap < gmin ? gap : gmin;
        const int b = gap < -1024 ? 0 : gap < 0 ? 1 : gap < 1024 ? 2 : 3;  // gap bins: < -1024, [-1024, 0), [0, 1024), >= 1024
        bt[b]++; bf[b] += ts > 0;
      }
    }
    o[4] += lng; o[6] = gn; o[10] = (unsigned long long)gsum; o[11] = gmax; o[12] = (unsigned long long)gmin;
    for (int b = 0; b < 4; b++) { o[16 + b] = bt[b]; o[20 + b] = bf[b]; }
    *stop = 1;
  } else if (me == rcta && warp == (REMOTE ? 0u : 1u)) {  // R, all 32 lanes
    const unsigned st = REMOTE ? mapa(stage0, 0) : stage0, ack = REMOTE ? mapa(bars0, 0) : bars0;
    unsigned long long stale = 0, fresh = 0, fired = 0, trials = 0, lng = 0;
    for (int t = 0; t <= iters; t++) {
      const unsigned par = (unsigned)t & 1u;
      const unsigned cur = (unsigned)((((unsigned long long)cid * (iters + 1) + t) * STAGE_BYTES) % SRC_BYTES / 4);
      const unsigned prev = (unsigned)((((unsigned long long)cid * (iters + 1) + t + (SRC_BYTES / STAGE_BYTES) - 1) * STAGE_BYTES) % SRC_BYTES / 4);
      unsigned s = 0, f = 0, w = 0;
      unsigned long long tr;
      if (ROW == REARLY) { tr = stamp<REMOTE>(); read_count<REMOTE>(st, cur, prev, lane, s, f); WAIT_EMPTY(REMOTE, false, w, bars0, par); }
      else {
        WAIT_EMPTY(REMOTE, ROW != RRELAXED, w, bars0, par);
        if (SPREAD) {
          const unsigned long long t0 = clk(), d = (((unsigned)t * 2654435761u) ^ (cid * 40503u)) >> 20 & 4095u;
          while (clk() - t0 < d) {}
        }
        tr = stamp<REMOTE>(); read_count<REMOTE>(st, cur, prev, lane, s, f);
      }
      const unsigned ts = __reduce_add_sync(0xffffffffu, s), tf = __reduce_add_sync(0xffffffffu, f);
      if (t > 0) { stale += ts; fresh += tf; fired += ts > 0; trials++; }
      lng += w;
      if (lane == 0) {
        if (REMOTE) {
          asm volatile("st.shared::cluster.u64 [%0+32], %1;" :: "r"(ack), "l"(tr) : "memory");
          asm volatile("st.shared::cluster.u32 [%0+40], %1;" :: "r"(ack), "r"(ts) : "memory");
          asm volatile("fence.proxy.async.shared::cluster;" ::: "memory");
          asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0+16];" :: "r"(ack) : "memory");
        } else {
          asm volatile("st.shared.u64 [%0+32], %1;" :: "r"(ack), "l"(tr) : "memory");
          asm volatile("st.shared.u32 [%0+40], %1;" :: "r"(ack), "r"(ts) : "memory");
          asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
          asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 _, [%0+16];" :: "r"(ack) : "memory");
        }
      }
      __syncwarp();
    }
    if (lane == 0) { o[0] = trials; o[1] = stale; o[2] = trials * 16384ull - stale - fresh; o[3] = fired; o[14] = fresh; o[15] += lng; }
    if (REMOTE && lane == 0) *stop = 1;  // R's CTA's flood (flood 2)
  }
  if (COMMIT && me == 0 && warp == 0) {
    __syncwarp();
    unsigned taddr = *(volatile unsigned*)(smem + BARS_OFF + 48);
    asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 32;" :: "r"(taddr) : "memory");
  }
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

__global__ void init_src(unsigned* p, size_t n) {
  for (size_t i = blockIdx.x * (size_t)blockDim.x + threadIdx.x; i < n; i += (size_t)gridDim.x * blockDim.x) p[i] = (unsigned)i;
}

typedef void (*Kern)(int, unsigned, const unsigned*, const unsigned*, const unsigned*, unsigned long long*);
struct Row { std::string name; Kern k; bool remote; };

#define R3(REM, ROW, pre)                                                                    \
  rows.push_back({std::string(pre) + ROWNAMES[ROW] + "_f0", probe<REM, ROW, 0>, REM});       \
  rows.push_back({std::string(pre) + ROWNAMES[ROW] + "_f1", probe<REM, ROW, 1>, REM});       \
  rows.push_back({std::string(pre) + ROWNAMES[ROW] + "_f2", probe<REM, ROW, 2>, REM})
#define ALLROWS(REM, pre)                                                                    \
  R3(REM, QCOPY, pre); R3(REM, QCOMMIT, pre); R3(REM, QARRIVE, pre); R3(REM, CRELEASE, pre); \
  R3(REM, KCOPY, pre); R3(REM, KCOMMIT, pre); R3(REM, KARRIVE, pre); R3(REM, RRELAXED, pre); R3(REM, REARLY, pre)
static std::vector<Row> table() {
  std::vector<Row> rows;
  ALLROWS(false, "l_");
  R3(false, KCOPYD, "l_"); R3(false, KARRIVED, "l_");
  R3(true, KCOPYD, "x_"); R3(true, KARRIVED, "x_");
  R3(false, KCOMMITD, "l_"); R3(true, KCOMMITD, "x_");
  ALLROWS(true, "x_");
  return rows;
}

#define CK(x) do { cudaError_t e_ = (x); if (e_) { printf("CUDA error %s at %s:%d\n", cudaGetErrorString(e_), __FILE__, __LINE__); return 1; } } while (0)

int main(int argc, char** argv) {
  // usage: test [iters] [launches] [row-prefix ...]
  const int iters = argc > 1 ? atoi(argv[1]) : 50000;
  const int launches = argc > 2 ? atoi(argv[2]) : 2;
  // CLUSTER=4 places R (remote rows) in rank 3, on another TPC than rank 0 (a two-CTA cluster takes SMs 2k and 2k+1)
  const unsigned csize = getenv("CLUSTER") ? (unsigned)atoi(getenv("CLUSTER")) : 2u, rrank = csize - 1;
  if (csize < 2 || csize > 8) { printf("CLUSTER must be 2..8\n"); return 2; }
  std::vector<std::string> want;
  for (int a = 3; a < argc; a++) want.push_back(argv[a]);
  cudaDeviceProp pr; CK(cudaGetDeviceProperties(&pr, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device=%s sm_count=%d cc=%d.%d driver=%d iters=%d launches=%d cluster=%u r_rank=%u\n", pr.name, pr.multiProcessorCount, pr.major, pr.minor, drv, iters, launches, csize, rrank);
  const size_t dyn = pr.sharedMemPerBlockOptin - 1024;  // one CTA per SM
  unsigned *gsrc, *gsrc16, *gflood, *scratch; unsigned long long* out;
  const size_t scratchBytes = 256ull << 20, floodBytes = 512ull << 20;
  const int maxcta = 512;
  CK(cudaMalloc(&gsrc, SRC_BYTES));
  CK(cudaMalloc(&gsrc16, 256));
  CK(cudaMalloc(&gflood, floodBytes));
  CK(cudaMalloc(&scratch, scratchBytes));
  CK(cudaMalloc(&out, (size_t)maxcta * 32 * 8));
  init_src<<<1024, 256>>>(gsrc, SRC_BYTES / 4);
  CK(cudaMemset(gsrc16, 0xab, 256));
  CK(cudaMemset(gflood, 0x11, floodBytes));
  CK(cudaDeviceSynchronize());
  std::vector<unsigned long long> h((size_t)maxcta * 32);
  for (const Row& row : table()) {
    bool on = want.empty();
    for (const auto& w : want) on |= row.name.compare(0, w.size(), w) == 0;
    if (!on) continue;
    const unsigned cs = row.remote ? csize : 1u;
    CK(cudaFuncSetAttribute(row.k, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)dyn));
    cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = cs; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    cudaLaunchConfig_t q = {}; q.gridDim = dim3(cs, 1, 1); q.blockDim = dim3(256, 1, 1); q.dynamicSmemBytes = dyn; q.attrs = at; q.numAttrs = 1;
    int ncl = 0; CK(cudaOccupancyMaxActiveClusters(&ncl, (void*)row.k, &q));
    if (ncl <= 0 || ncl * (int)cs > maxcta) { printf("%s: cluster capacity %d\n", row.name.c_str(), ncl); return 1; }
    unsigned long long trials = 0, stale = 0, other = 0, fired = 0, fresh = 0, lng = 0, gn = 0, gmax = 0, same_tpc = 0, bt[4] = {0, 0, 0, 0}, bf[4] = {0, 0, 0, 0};
    long long gsum = 0, gmin = 0x7fffffffffffffffll;
    for (int l = 0; l < launches; l++) {
      CK(cudaMemset(scratch, l + 1, scratchBytes));  // evict the source from L2
      CK(cudaMemset(out, 0, h.size() * 8));
      cudaLaunchConfig_t cfg = q; cfg.gridDim = dim3(cs * ncl, 1, 1);
      CK(cudaLaunchKernelEx(&cfg, row.k, iters, rrank, (const unsigned*)gsrc, (const unsigned*)gsrc16, (const unsigned*)gflood, out));
      cudaError_t e = cudaDeviceSynchronize();
      if (e) { printf("%s: CUDA error %s\n", row.name.c_str(), cudaGetErrorString(e)); return 1; }
      CK(cudaMemcpy(h.data(), out, h.size() * 8, cudaMemcpyDeviceToHost));
      for (int c = 0; c < ncl; c++) {
        const unsigned long long* w = &h[32 * (cs * c)];                       // rank 0: W
        const unsigned long long* r = &h[32 * (cs * c + (row.remote ? rrank : 0))];  // R's CTA
        trials += r[0]; stale += r[1]; other += r[2]; fired += r[3]; fresh += r[14]; lng += w[4] + r[15];
        gn += w[6]; gsum += (long long)w[10];
        for (int b = 0; b < 4; b++) { bt[b] += w[16 + b]; bf[b] += w[20 + b]; }
        if (w[6]) { gmax = w[11] > gmax ? w[11] : gmax; gmin = (long long)w[12] < gmin ? (long long)w[12] : gmin; }
        same_tpc += row.remote && (w[5] / 2 == r[5] / 2);
      }
    }
    printf("ROW %-14s ctas %d trials %llu words %llu stale %llu other %llu fired %llu long %llu", row.name.c_str(), ncl * (int)cs, trials,
           trials * 16384ull, stale, other, fired, lng);
    if (gn) printf(" gap_unit %s gap_mean %.0f gap_min %lld gap_max %llu fired/trials_by_gap <-1024 %llu/%llu [-1024,0) %llu/%llu [0,1024) %llu/%llu >=1024 %llu/%llu",
                   row.remote ? "ns" : "cycles", (double)gsum / gn, gmin, gmax, bf[0], bt[0], bf[1], bt[1], bf[2], bt[2], bf[3], bt[3]);
    if (row.remote) printf(" same_tpc %llu", same_tpc);
    printf("\n");
    fflush(stdout);
  }
  return 0;
}
