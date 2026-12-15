// cross-phase (HWX1, T1460): does an acquiring wait on phase 1 of an mbarrier see the data a release arrive
// published in phase 0, when phase 1 was completed by another thread's relaxed arrive?
//
// Threads, all lane 0 of their warp: C (rank 0 warp 0), B (rank 0 warp 1), A (rank 0 warp 2 in `local` rows, rank 1
// warp 0 in `remote` rows). FULL is a count-one barrier in rank 0; every trial i completes two of its phases, 2i
// (parity 0) and 2i+1 (parity 1), so each parity wait names the trial's own phase, never a fresh barrier's phase -1.
// SIG_A (in A's CTA) and SIG_B (rank 0) are count-one barriers by which C releases A and B once per trial (relaxed
// arrives), so neither runs ahead of what C has observed (T573, T630).
//
// Shapes (C's program; X completes phase 2i, Y phase 2i+1):
//   q  (question)   X = A, Y = B. C: signal X; wait parity 0 relaxed; signal Y; wait parity 1 ACQUIRE; read.
//   d  (direct)     X = A, Y = B. C: signal X; wait parity 0 ACQUIRE; read; signal Y; wait parity 1 relaxed.
//   p1 (phase 1)    X = B, Y = A. C: signal X; wait parity 0 relaxed; signal Y; wait parity 1 ACQUIRE; read.
//   e  (early)      X = A, Y = B. C: signal X; read; then both phases with relaxed waits (detector check only).
//   qr (no acquire) as q with C's phase-1 wait relaxed: does the acquire matter at all (T083b's, T740's CHAIN_RLX)?
//   ql (late)       as q with A's relaxed arrive BEFORE its store: the window at the chain's length (T740's LATE).
//   qa (acquiring)  X = A, Y = B, no relaxed wait anywhere (the front end refuses relaxed waits, D113): C signals A and
//                   B at once; B waits parity 0 ACQUIRE, arrives relaxed (phase 2i+1), then arrives relaxed on SIG_C;
//                   C waits SIG_C ACQUIRE, then parity 1 ACQUIRE, and reads. B's relaxed arrives release nothing, so
//                   PTX's phase rule gives C nothing of A; the atomic (observation-order) reading gives it A's store.
//                   But B's relaxed signal does not oblige C's parity-1 wait, in PTX, to read past the fresh barrier.
//   qb (separating) as qa (remote rows only) with B's phase-0 wait .acquire.cta (its scope misses A, so it does not
//                   synchronize with A's arrive) and B's signal to C .release.cluster: C's acquire of SIG_C makes its
//                   parity-1 wait read B's phase-1 arrive, and only a relay through B's relaxed arrive (the atomic
//                   reading) gives C A's store; PTX's phase rule does not.
//   qc (relay .cta) as qb with B's arrive on FULL .relaxed.cta: its scope misses A, so even read as an atomic operation
//                   it relays nothing in PTX (not morally strong with A's arrive); a rule granting any later phase does.
//   qf (fence)      as qb with A's release spelled fence.acq_rel.cluster then a relaxed remote arrive (its calibration
//                   is qbcal's binary).
// A: wait SIG_A; store v = i + 1 to the data word; arrive on FULL (`rel`: release at the row's scope; `rlx`: relaxed).
// B: wait SIG_B; relaxed arrive on FULL at the row's scope. C counts a read below v as stale.
// Scope: remote rows use .cluster for A's arrive, B's arrive and C's waits (so the PTX relay through B's arrive is
// morally strong); local rows use .cta.
// Data: `g` a global word (one per cluster, 1 KiB apart; A stores it with st.relaxed at the row's scope, since
// ptxas issues a weak st.global after a relaxed remote arrive; C reads it weakly), `s` a word of rank 0's shared memory (A stores it through
// st.shared::cluster in remote rows, st.shared in local rows).
// Flood (warps 3..8 of A's CTA, until A finishes): 0 none; 1 st.shared::cluster stores to the peer CTA's far region
// (T370's flood); 2 coalesced st.global stores to a per-warp 8 KiB region.
// Every wait is bounded (2^20 polls); a timeout ends that thread's trials and is counted (`aborts`, row void).
// Rows are template instantiations: no runtime switch before an mbarrier probe (failure mode 5).
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>

#define LIMIT "1048576"

__device__ __forceinline__ unsigned saddr(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) {
  unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(x) : "r"(a), "r"(r)); return x;
}
__device__ __forceinline__ unsigned crank() { unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned smid() { unsigned r; asm volatile("mov.u32 %0, %%smid;" : "=r"(r)); return r; }

// Bounded parity wait; returns 1 on timeout.
#define WAITB(res, a, par, semsc)                                                                   \
  asm volatile("{\n\t.reg .pred q;\n\t.reg .u32 n;\n\tmov.u32 n, 0;\n\t"                            \
               "LW:\n\tmbarrier.try_wait.parity." semsc ".shared::cta.b64 q, [%1], %2;\n\t"         \
               "@q bra LD;\n\tadd.u32 n, n, 1;\n\tsetp.lt.u32 q, n, " LIMIT ";\n\t@q bra LW;\n\t"   \
               "mov.u32 %0, 1;\n\tbra LE;\n\tLD:\n\tmov.u32 %0, 0;\n\tLE:\n\t}"                     \
               : "=r"(res) : "r"(a), "r"(par) : "memory")

template <bool REMOTE> __device__ __forceinline__ void arrive_relaxed_local(unsigned a) {
  if (REMOTE) asm volatile("{ .reg .b64 s; mbarrier.arrive.relaxed.cluster.shared::cta.b64 s, [%0]; }" :: "r"(a) : "memory");
  else        asm volatile("{ .reg .b64 s; mbarrier.arrive.relaxed.cta.shared::cta.b64 s, [%0]; }" :: "r"(a) : "memory");
}
// C's signal to A's SIG_A: a remote arrive in remote rows.
template <bool REMOTE> __device__ __forceinline__ void signal_a(unsigned a) {
  if (REMOTE) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(a) : "memory");
  else        asm volatile("{ .reg .b64 s; mbarrier.arrive.relaxed.cta.shared::cta.b64 s, [%0]; }" :: "r"(a) : "memory");
}
template <bool REMOTE> __device__ __forceinline__ void arrive_release_local(unsigned a) {
  if (REMOTE) asm volatile("{ .reg .b64 s; mbarrier.arrive.release.cluster.shared::cta.b64 s, [%0]; }" :: "r"(a) : "memory");
  else        asm volatile("{ .reg .b64 s; mbarrier.arrive.release.cta.shared::cta.b64 s, [%0]; }" :: "r"(a) : "memory");
}
template <bool REMOTE> __device__ __forceinline__ unsigned wait_relaxed(unsigned a, unsigned par) {
  unsigned r;
  if (REMOTE) WAITB(r, a, par, "relaxed.cluster"); else WAITB(r, a, par, "relaxed.cta");
  return r;
}
template <bool REMOTE> __device__ __forceinline__ unsigned wait_acquire(unsigned a, unsigned par) {
  unsigned r;
  if (REMOTE) WAITB(r, a, par, "acquire.cluster"); else WAITB(r, a, par, "acquire.cta");
  return r;
}

enum { Q = 0, D = 1, P1 = 2, E = 3, QR = 4, QL = 5, QA = 6, QB = 7, QC = 8, QF = 9 };  // QA and later: acquiring waits only

template <bool REMOTE, bool SHARED, int SHAPE, bool REL, int FLOOD>
__global__ void __launch_bounds__(288, 1)
probe(int iters, unsigned csize, unsigned arank_remote, unsigned* gdata, unsigned* gflood, unsigned long long* out) {
  extern __shared__ __align__(16) unsigned long long smem[];  // [0] FULL [1] SIG_A [2] SIG_B [3] data [4] stop [5] SIG_C
  unsigned* sdata = (unsigned*)&smem[3];
  volatile unsigned* stop = (volatile unsigned*)&smem[4];
  const unsigned me = crank(), warp = threadIdx.x / 32, lane = threadIdx.x % 32;
  const unsigned cid = blockIdx.x / csize, arank = REMOTE ? arank_remote : 0u;
  if (threadIdx.x == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[0])) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[1])) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[2])) : "memory");
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(saddr(&smem[5])) : "memory");
    *sdata = 0; *stop = 0;
  }
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
  unsigned long long* o = out + 8ull * blockIdx.x;
  if (threadIdx.x == 0) o[7] = smid();

  if (FLOOD && me == arank && warp >= 3) {  // flood warps of A's CTA
    unsigned x = 0;
    if (FLOOD == 1) {
      const unsigned far_remote = mapa(saddr(&smem[512 + 64 * warp]), me == 0 ? 1u : 0u) + 4 * lane;  // C's CTA, or rank 1 in l_ rows
      while (*stop == 0) {
        #pragma unroll
        for (int k = 0; k < 64; k++) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(far_remote), "r"(++x) : "memory");
      }
    } else {
      unsigned long long f;
      asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(f) : "l"(gflood + ((size_t)blockIdx.x * 9 + warp) * 2048 + lane));
      while (*stop == 0) {
        #pragma unroll
        for (int k = 0; k < 64; k++) asm volatile("st.global.u32 [%0], %1;" :: "l"(f + 128ull * k), "r"(++x) : "memory");
      }
    }
  }

  unsigned long long d;  // the cluster's global data word, as a .global address
  asm volatile("cvta.to.global.u64 %0, %1;" : "=l"(d) : "l"(gdata + (size_t)cid * 256));
  const unsigned full0 = saddr(&smem[0]), siga0 = saddr(&smem[1]), sigb0 = saddr(&smem[2]), sigc0 = saddr(&smem[5]);

  if (me == 0 && threadIdx.x == 0) {  // C
    const unsigned siga = REMOTE ? mapa(siga0, arank) : siga0;
    unsigned long long stale = 0, other = 0, tot = 0, ab = 0;
    for (int i = 0; i < iters; i++) {
      const unsigned v = (unsigned)(i + 1);
      unsigned r = 0, t = 0;
      if (SHAPE == P1) arrive_relaxed_local<REMOTE>(sigb0); else signal_a<REMOTE>(siga);
      if (SHAPE >= QA) {  // acquiring waits only: B tells C once it has completed phase 1
        arrive_relaxed_local<REMOTE>(sigb0);
        t |= wait_acquire<REMOTE>(sigc0, (unsigned)(i & 1));
        t |= wait_acquire<REMOTE>(full0, 1);
        if (SHARED) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(saddr(sdata)) : "memory");
        else        asm volatile("ld.global.u32 %0, [%1];" : "=r"(r) : "l"(d) : "memory");
      } else if (SHAPE == E) {  // detector check: read before any wait, then complete the trial's two phases
        if (SHARED) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(saddr(sdata)) : "memory");
        else        asm volatile("ld.global.u32 %0, [%1];" : "=r"(r) : "l"(d) : "memory");
        t |= wait_relaxed<REMOTE>(full0, 0);
        arrive_relaxed_local<REMOTE>(sigb0);
        t |= wait_relaxed<REMOTE>(full0, 1);
      } else if (SHAPE == D) {
        t |= wait_acquire<REMOTE>(full0, 0);
        if (SHARED) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(saddr(sdata)) : "memory");
        else        asm volatile("ld.global.u32 %0, [%1];" : "=r"(r) : "l"(d) : "memory");
        arrive_relaxed_local<REMOTE>(sigb0);
        t |= wait_relaxed<REMOTE>(full0, 1);
      } else {
        t |= wait_relaxed<REMOTE>(full0, 0);
        if (SHAPE == P1) signal_a<REMOTE>(siga); else arrive_relaxed_local<REMOTE>(sigb0);
        if (SHAPE == QR) t |= wait_relaxed<REMOTE>(full0, 1); else t |= wait_acquire<REMOTE>(full0, 1);
        if (SHARED) asm volatile("ld.shared.u32 %0, [%1];" : "=r"(r) : "r"(saddr(sdata)) : "memory");
        else        asm volatile("ld.global.u32 %0, [%1];" : "=r"(r) : "l"(d) : "memory");
      }
      if (t) { ab++; break; }
      stale += (r < v); other += (r > v); tot++;
    }
    o[0] = stale; o[1] = other; o[2] = tot; o[3] = ab;
  } else if (me == 0 && threadIdx.x == 32) {  // B
    unsigned long long ab = 0;
    for (int i = 0; i < iters; i++) {
      unsigned t = wait_relaxed<REMOTE>(sigb0, (unsigned)(i & 1));
      if (t) { ab++; break; }
      if (SHAPE >= QA) {
        if (SHAPE == QA ? wait_acquire<REMOTE>(full0, 0) : wait_acquire<false>(full0, 0)) { ab++; break; }
        if (SHAPE == QC) arrive_relaxed_local<false>(full0); else arrive_relaxed_local<REMOTE>(full0);
        if (SHAPE == QA) arrive_relaxed_local<REMOTE>(sigc0); else arrive_release_local<REMOTE>(sigc0);
      } else {
        arrive_relaxed_local<REMOTE>(full0);
      }
    }
    o[4] = ab;
  } else if (me == arank && threadIdx.x == (REMOTE ? 0u : 64u)) {  // A
    const unsigned full = REMOTE ? mapa(full0, 0) : full0;
    const unsigned sd = REMOTE ? mapa(saddr(sdata), 0) : saddr(sdata);
    unsigned long long ab = 0;
    for (int i = 0; i < iters; i++) {
      const unsigned v = (unsigned)(i + 1);
      unsigned t = wait_relaxed<REMOTE>(siga0, (unsigned)(i & 1));
      if (t) { ab++; break; }
      if (SHAPE == QL) {  // late: the relaxed arrive first, then the store
        if (REMOTE) asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(full) : "memory");
        else        asm volatile("{ .reg .b64 s; mbarrier.arrive.relaxed.cta.shared::cta.b64 s, [%0]; }" :: "r"(full) : "memory");
      }
      if (SHARED) {
        if (REMOTE) asm volatile("st.shared::cluster.u32 [%0], %1;" :: "r"(sd), "r"(v) : "memory");
        else        asm volatile("st.shared.u32 [%0], %1;" :: "r"(sd), "r"(v) : "memory");
      } else {
        // strong relaxed: ptxas 12.9 and 13.3 issue a weak st.global after a relaxed remote arrive (calibration rows)
        if (REMOTE) asm volatile("st.relaxed.cluster.global.u32 [%0], %1;" :: "l"(d), "r"(v) : "memory");
        else        asm volatile("st.relaxed.cta.global.u32 [%0], %1;" :: "l"(d), "r"(v) : "memory");
      }
      if (SHAPE == QF && REL) asm volatile("fence.acq_rel.cluster;" ::: "memory");
      if (SHAPE == QL) {
      } else if (REMOTE) {
        if (REL && SHAPE != QF) asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(full) : "memory");
        else                    asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(full) : "memory");
      } else {
        if (REL) asm volatile("{ .reg .b64 s; mbarrier.arrive.release.cta.shared::cta.b64 s, [%0]; }" :: "r"(full) : "memory");
        else     asm volatile("{ .reg .b64 s; mbarrier.arrive.relaxed.cta.shared::cta.b64 s, [%0]; }" :: "r"(full) : "memory");
      }
    }
    o[5] = ab;
    *stop = 1;
  }
  __syncthreads();
  asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory");
}

typedef void (*Kern)(int, unsigned, unsigned, unsigned*, unsigned*, unsigned long long*);
struct Row { std::string name; Kern k; const char* role; };

#define R(REMOTE, SHARED, SHAPE, REL, FLOOD, name, role) rows.push_back({name, probe<REMOTE, SHARED, SHAPE, REL, FLOOD>, role})
static std::vector<Row> table() {
  std::vector<Row> rows;
  // remote rows (A in rank 1), each data kind, flood 1 (T370's) and 0
#define REMOTE_ROWS(SH, sh, F, f)                                                                              \
  R(true, SH, Q,  true,  F, "x_q_"     sh "_f" f, "question: A release.cluster completes phase 0, B relaxed phase 1, C acquires phase 1"); \
  R(true, SH, Q,  false, F, "x_qcal_"  sh "_f" f, "calibration: as x_q with A's arrive relaxed");                         \
  R(true, SH, D,  true,  F, "x_d_"     sh "_f" f, "control (PTX grants): C acquires phase 0, A's own phase");             \
  R(true, SH, D,  false, F, "x_dcal_"  sh "_f" f, "calibration: as x_d with A's arrive relaxed");                         \
  R(true, SH, P1, true,  F, "x_p1_"    sh "_f" f, "control (PTX grants): B relaxed phase 0, A release phase 1, C acquires phase 1"); \
  R(true, SH, P1, false, F, "x_p1cal_" sh "_f" f, "calibration: as x_p1 with A's arrive relaxed");                       \
  R(true, SH, E,  true,  F, "x_e_"     sh "_f" f, "detector check: C reads before waiting");                             \
  R(true, SH, QR, true,  F, "x_qr_"    sh "_f" f, "as x_q with C's phase-1 wait relaxed (no acquire anywhere)");          \
  R(true, SH, QL, false, F, "x_ql_"    sh "_f" f, "late: as x_qcal with A's arrive before its store");                   \
  R(true, SH, QA, true,  F, "x_qa_"    sh "_f" f, "question, acquiring waits only: B acquires phase 0, relays relaxed, signals C relaxed"); \
  R(true, SH, QA, false, F, "x_qacal_" sh "_f" f, "calibration: as x_qa with A's arrive relaxed");                       \
  R(true, SH, QB, true,  F, "x_qb_"    sh "_f" f, "question, separating: B acquires phase 0 at .cta, relays relaxed, signals C release.cluster"); \
  R(true, SH, QB, false, F, "x_qbcal_" sh "_f" f, "calibration: as x_qb with A's arrive relaxed");                       \
  R(true, SH, QC, true,  F, "x_qc_"    sh "_f" f, "as x_qb with B's relay arrive .relaxed.cta (its scope misses A)");    \
  R(true, SH, QC, false, F, "x_qccal_" sh "_f" f, "calibration: as x_qc with A's arrive relaxed");                       \
  R(true, SH, QF, true,  F, "x_qf_"    sh "_f" f, "as x_qb with A's release spelled fence.acq_rel.cluster + relaxed arrive")
  REMOTE_ROWS(false, "g", 1, "1"); REMOTE_ROWS(true, "s", 1, "1");
  REMOTE_ROWS(false, "g", 0, "0"); REMOTE_ROWS(true, "s", 0, "0");
#define LOCAL_ROWS(SH, sh, F, f)                                                                               \
  R(false, SH, Q,  true,  F, "l_q_"     sh "_f" f, "question (one CTA): A release.cta phase 0, B relaxed phase 1, C acquires phase 1"); \
  R(false, SH, Q,  false, F, "l_qcal_"  sh "_f" f, "calibration: as l_q with A's arrive relaxed");                        \
  R(false, SH, D,  true,  F, "l_d_"     sh "_f" f, "control (PTX grants): C acquires phase 0");                           \
  R(false, SH, D,  false, F, "l_dcal_"  sh "_f" f, "calibration: as l_d with A's arrive relaxed");                        \
  R(false, SH, P1, true,  F, "l_p1_"    sh "_f" f, "control (PTX grants): A release.cta completes phase 1");               \
  R(false, SH, P1, false, F, "l_p1cal_" sh "_f" f, "calibration: as l_p1 with A's arrive relaxed");                      \
  R(false, SH, E,  true,  F, "l_e_"     sh "_f" f, "detector check: C reads before waiting");                            \
  R(false, SH, QR, true,  F, "l_qr_"    sh "_f" f, "as l_q with C's phase-1 wait relaxed (no acquire anywhere)");         \
  R(false, SH, QL, false, F, "l_ql_"    sh "_f" f, "late: as l_qcal with A's arrive before its store");                  \
  R(false, SH, QA, true,  F, "l_qa_"    sh "_f" f, "question (one CTA), acquiring waits only");                          \
  R(false, SH, QA, false, F, "l_qacal_" sh "_f" f, "calibration: as l_qa with A's arrive relaxed")
  LOCAL_ROWS(false, "g", 2, "2"); LOCAL_ROWS(true, "s", 2, "2");
  LOCAL_ROWS(false, "g", 1, "1"); LOCAL_ROWS(true, "s", 1, "1");
  LOCAL_ROWS(false, "g", 0, "0"); LOCAL_ROWS(true, "s", 0, "0");
  return rows;
}

int main(int argc, char** argv) {
  // usage: test [iters] [launches] [row-prefix ...]
  const int iters = argc > 1 ? atoi(argv[1]) : 100000;
  const int launches = argc > 2 ? atoi(argv[2]) : 1;
  // CLUSTER=4 places A (remote rows) in rank 3, on another TPC than rank 0 (a two-CTA cluster takes SMs 2k and 2k+1)
  const unsigned csize = getenv("CLUSTER") ? (unsigned)atoi(getenv("CLUSTER")) : 2u, arank = csize - 1;
  if (csize < 2 || csize > 8) { printf("CLUSTER must be 2..8\n"); return 2; }
  std::vector<std::string> want;
  for (int a = 3; a < argc; a++) want.push_back(argv[a]);
  cudaDeviceProp pr; cudaGetDeviceProperties(&pr, 0);
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device=%s sm_count=%d cc=%d.%d driver=%d iters=%d launches=%d cluster=%u a_rank=%u\n", pr.name, pr.multiProcessorCount, pr.major, pr.minor, drv, iters, launches, csize, arank);
  const size_t dyn = pr.sharedMemPerBlockOptin - 1024;  // one CTA per SM: the ranks sit on different SMs
  unsigned *gdata, *gflood; unsigned long long* out;
  const int maxcl = 128;
  cudaMalloc(&gdata, (size_t)maxcl * 256 * 4);
  cudaMalloc(&gflood, (size_t)8 * maxcl * 9 * 2048 * 4);
  cudaMalloc(&out, (size_t)8 * maxcl * 8 * 8);
  std::vector<unsigned long long> h(8 * maxcl * 8);
  for (const Row& row : table()) {
    bool on = want.empty();
    for (const auto& w : want) on |= row.name.compare(0, w.size(), w) == 0;
    if (!on) continue;
    cudaFuncSetAttribute(row.k, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)dyn);
    cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = csize; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    cudaLaunchConfig_t q = {}; q.gridDim = dim3(csize, 1, 1); q.blockDim = dim3(288, 1, 1); q.dynamicSmemBytes = dyn; q.attrs = at; q.numAttrs = 1;
    int ncl = 0; cudaOccupancyMaxActiveClusters(&ncl, (void*)row.k, &q);
    if (ncl <= 0 || ncl > maxcl) { printf("%s: cluster capacity %d\n", row.name.c_str(), ncl); return 1; }
    unsigned long long stale = 0, other = 0, tot = 0, ab = 0, pairs_same = 0, pairs_tpc = 0;
    for (int l = 0; l < launches; l++) {
      cudaMemset(gdata, 0, (size_t)maxcl * 256 * 4);
      cudaMemset(out, 0, h.size() * 8);
      cudaLaunchConfig_t cfg = q; cfg.gridDim = dim3(csize * ncl, 1, 1);
      cudaError_t e = cudaLaunchKernelEx(&cfg, row.k, iters, csize, arank, gdata, gflood, out);
      if (!e) e = cudaDeviceSynchronize();
      if (e) { printf("%s: CUDA error %s\n", row.name.c_str(), cudaGetErrorString(e)); return 1; }
      cudaMemcpy(h.data(), out, h.size() * 8, cudaMemcpyDeviceToHost);
      for (int c = 0; c < ncl; c++) {
        const unsigned long long* r0 = &h[8 * (csize * c)];           // rank 0: C, B
        const unsigned long long* r1 = &h[8 * (csize * c + arank)];   // A's rank in remote rows
        stale += r0[0]; other += r0[1]; tot += r0[2];
        ab += r0[3] + r0[4] + r0[5] + r1[5];
        pairs_same += (r0[7] == r1[7]);
        pairs_tpc += (r0[7] / 2 == r1[7] / 2);  // SMs 2k and 2k+1, likely one TPC
      }
    }
    printf("ROW %-12s clusters %d trials %llu stale %llu other %llu aborts %llu same_sm %llu same_tpc %llu  # %s\n", row.name.c_str(),
           ncl, tot, stale, other, ab, pairs_same, pairs_tpc, row.role);
    fflush(stdout);
  }
  return 0;
}
