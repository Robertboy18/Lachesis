// T1507: is the pending-count increment of cp.async.mbarrier.arrive (no .noinc) ever lost, or does
// it ever overwrite, against other threads' arrivals on the same mbarrier? S:29758-29760: "the pending count of the
// mbarrier object is incremented by 1 prior to the asynchronous arrive-on operation"; nothing in PTX makes that update
// atomic with another thread's mbarrier.arrive (the model does: D-C1, Lachesis/SURFACE.md). Litmus shape:
// help/broken-eleven litmus/mbarrier/cp-async-weak-tx-vs-peer-arrive-clean.
//
// Clusters of CL CTAs, 128 threads per CTA; CTA 0 owns one mbarrier B, initialised to the round's expected count E.
// Round k (from 0): the issuer (CTA 0 warp 0 lane 0; all 32 lanes in _warp rows) makes a token arrive (P1), then K = 32
// pairs (cp.async.ca 4 bytes; cp.async.mbarrier.arrive) on B with a 0-31 cycle spin between pairs, each pair a +1 then,
// when its copy lands, an arrive-on (net zero), then a second token arrive (P2); (a) lane 0 of CTA 0's warps 1-3 make M
// token arrives each, (b) lane 0 of every warp of CTAs 1..CL-1 make M remote arrives each (mapa), each after a 0-511
// cycle spin; arrives are .release/.relaxed x .cta/.cluster by row (mix: chosen per arrive). E = 2 + 3M (a) +
// 4(CL-1)M (b). The issuer then waits for phase k (bounded), and after one fence.acq_rel.cluster writes go = k+1 into
// every CTA of the cluster, its own last; (a) and (b) poll it before round k+1, so no update of round k+1 is made
// before phase k completed. Overlap (state words): P1's and P2's tokens give the pending count before each; their
// difference less one is the number of other arrivals that landed on B between them, i.e. among the burst's increments
// (overlap, summed; overlap_rounds, rounds with any).
// Detectors: stuck (phase k not complete within BUDGET cycles); early (a token arrive of round k whose token, the state
// before the update, shows phase k already complete: bit 63 against k & 1, T166/T1404); drift (after the last round and
// a cluster barrier, one token arrive by the issuer reads the pending count of the next phase, bits 43-62 = 2^20 -
// pending: anything but E means an arrival was lost or counted twice in some phase, the stray arrival having carried
// over); txdebt (E - 1 more arrivals then fail to complete that phase: a nonzero tx-count carried over); pend_bad (a
// token's pending count outside 1..E + K x issuers).
// As compiled (sm_103a, sm_100a), the increment is SYNCS.ARRIVE.TRANS64.RED.A0T1, a +1 on the tx-count, and the
// arrive-on ARRIVES.LDGSTSBAR.64.TRANSCNT, its -1 when the copies land (.noinc: ARRIVES.LDGSTSBAR.64.ARVCNT, an arrival).
// A lost increment leaves the tx-count one short: the phase completes at its last arrival with a copy still in flight,
// or never; either way the -1 debt carries on, which shows as stuck (that round or later) or txdebt, not as early. A lost
// arrival shows as stuck; a doubled arrival or a lost arrive-on as early or drift; a doubled increment as stuck.
// Calibrations (one trial per cluster and launch, in a round chosen per cluster): cal_txlost (the issuer adds
// mbarrier.complete_tx 1 after that round's pairs: the -1 of a lost A0T1; must show stuck at that round or later, early,
// drift or txdebt), cal_skip (one arriver skips one arrive: must show stuck at that round), cal_dup (one arriver
// arrives once more: early or drift), cal_noinc (the issuer's first pair of that round is cp.async.mbarrier.arrive.noinc:
// an arrival without increment, which acts like cal_dup: early or drift).
// Output, one line per row: rounds, updates (counted per round), stuck, early, drift, txdebt, tokens, pend_min/max,
// pend_bad, harness (a go poll timing out), overlap, overlap_rounds, and for calibrations trials, hit (the expected
// detector fired) and wrong (another did, or a stuck round came before the chosen one).
// Usage: test [LAUNCHES [ROWFILTER]].
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <chrono>
#include <thread>
#include <unistd.h>
#include <cuda_runtime.h>

#ifndef ROUNDS
#define ROUNDS 4096
#endif
#define TPB 128
#define K 32         // pairs per round per issuing lane
#define M 4          // arrives per round per (a) or (b) thread
#define ABORT 0x80000000u
#define BUDGET (1ll << 27)       // cycles before a phase counts as stuck (about 70 ms)
#define GOBUDGET (1ll << 30)     // cycles before a go poll counts as a harness fault

#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) { printf("CUDA error %s at line %d: %s\n", cudaGetErrorName(e_), __LINE__, cudaGetErrorString(e_)); fflush(stdout); std::exit(2); } } while (0)

enum { MD_Q = 0, MD_NOINC = 1, MD_SKIP = 2, MD_DUP = 3, MD_TXLOST = 4 };
enum { S_RELCTA = 0, S_RLXCTA = 1, S_RELCL = 2, S_RLXCL = 3, S_MIX = 4 };

struct Res {
  unsigned long long rounds, updates, stuck, early, drift, txdebt, tokens, pend_bad, harness, trials, hit, wrong, overlap,
      overlap_rounds;
  unsigned pend_min, pend_max;
};
struct P { Res* res; const unsigned* gsrc; unsigned rounds, seed, kp; };

__host__ __device__ __forceinline__ unsigned mix32(unsigned x) {
  x ^= x >> 16; x *= 0x7feb352dU; x ^= x >> 15; x *= 0x846ca68bU; x ^= x >> 16; return x;
}
__device__ __forceinline__ unsigned saddr(const void* p) { return (unsigned)__cvta_generic_to_shared(p); }
__device__ __forceinline__ unsigned mapa(unsigned a, unsigned r) {
  unsigned x; asm volatile("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(x) : "r"(a), "r"(r)); return x;
}
__device__ __forceinline__ unsigned ctarank() { unsigned r; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(r)); return r; }
__device__ __forceinline__ unsigned clusterid() { unsigned r; asm volatile("mov.u32 %0, %%clusterid.x;" : "=r"(r)); return r; }
__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive;\n\tbarrier.cluster.wait;" ::: "memory");
}
__device__ __forceinline__ void spin(unsigned d) { const long long t0 = clock64(); while (clock64() - t0 < d) { } }

template <int S>
__device__ __forceinline__ unsigned long long arr_local(unsigned mb) {
  unsigned long long t;
  if constexpr (S == S_RELCTA) asm volatile("mbarrier.arrive.release.cta.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(mb) : "memory");
  else if constexpr (S == S_RLXCTA) asm volatile("mbarrier.arrive.relaxed.cta.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(mb) : "memory");
  else if constexpr (S == S_RELCL) asm volatile("mbarrier.arrive.release.cluster.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(mb) : "memory");
  else asm volatile("mbarrier.arrive.relaxed.cluster.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(mb) : "memory");
  return t;
}
template <int S>
__device__ __forceinline__ void arr_remote(unsigned rmb) {
  if constexpr (S == S_RELCTA) asm volatile("mbarrier.arrive.release.cta.shared::cluster.b64 _, [%0];" :: "r"(rmb) : "memory");
  else if constexpr (S == S_RLXCTA) asm volatile("mbarrier.arrive.relaxed.cta.shared::cluster.b64 _, [%0];" :: "r"(rmb) : "memory");
  else if constexpr (S == S_RELCL) asm volatile("mbarrier.arrive.release.cluster.shared::cluster.b64 _, [%0];" :: "r"(rmb) : "memory");
  else asm volatile("mbarrier.arrive.relaxed.cluster.shared::cluster.b64 _, [%0];" :: "r"(rmb) : "memory");
}
template <int S>
__device__ __forceinline__ unsigned long long arrive_l(unsigned mb, unsigned h) {
  if constexpr (S != S_MIX) return arr_local<S>(mb);
  else switch (h & 3) {
    case 0: return arr_local<0>(mb);
    case 1: return arr_local<1>(mb);
    case 2: return arr_local<2>(mb);
    default: return arr_local<3>(mb);
  }
}
template <int S>
__device__ __forceinline__ void arrive_r(unsigned rmb, unsigned h) {
  if constexpr (S != S_MIX) arr_remote<S>(rmb);
  else switch (h & 3) {
    case 0: arr_remote<0>(rmb); break;
    case 1: arr_remote<1>(rmb); break;
    case 2: arr_remote<2>(rmb); break;
    default: arr_remote<3>(rmb); break;
  }
}
__device__ __forceinline__ unsigned pend_of(unsigned long long tok) { return (1u << 20) - (unsigned)((tok >> 43) & 0xFFFFFu); }

// S arrive kind, WHO bit 0 (a) same-CTA arrivers, bit 1 (b) peer-CTA arrivers, ISSW all 32 lanes issue, CL cluster size,
// MD mode (question or calibration)
template <int S, int WHO, int ISSW, int CL, int MD>
__global__ void __launch_bounds__(TPB) kinc(P p) {
  __shared__ __align__(8) unsigned long long mbw;
  __shared__ unsigned go, early, stuck_round, harness;
  __shared__ __align__(16) unsigned dst[32 * K];
  constexpr unsigned NA = (WHO & 1) ? 3 : 0, NB = (WHO & 2) ? 4 * (CL - 1) : 0;
  constexpr unsigned E = 2 + (NA + NB) * M;
  const unsigned tid = threadIdx.x, w = tid >> 5, lane = tid & 31, rank = ctarank(), cl = clusterid();
  const unsigned mb = saddr(&mbw), rmb = mapa(mb, 0), gow = saddr(&go);
  // calibration choice: the round and the arriver (an (a) thread if any, else a (b) thread)
  const unsigned hc = mix32(p.seed ^ (cl * 0x9E3779B1u));
  const unsigned cr = 8 + hc % (p.rounds - 16);
  const unsigned cw = (WHO & 1) ? 1 + (hc >> 8) % 3 : (hc >> 8) % 4;           // warp of the chosen arriver
  const unsigned crk = (WHO & 1) ? 0 : 1 + (hc >> 12) % (CL - 1);              // its rank
  if (tid == 0) {
    go = 0; early = 0; stuck_round = 0xffffffffu; harness = 0;
    if (rank == 0) {
      asm volatile("mbarrier.init.shared::cta.b64 [%0], %1;" :: "r"(mb), "r"(E) : "memory");
      asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
    }
  }
  __syncthreads();
  cluster_sync();
  unsigned tokens = 0, pmin = 0xffffffffu, pmax = 0, pbad = 0, myearly = 0, ovl = 0, ovr = 0;
  const unsigned pmaxok = E + K * (ISSW ? 32 : 1);
  if (rank == 0 && w == 0) {
    // the issuer (and watcher, lane 0)
    const unsigned long long src = (unsigned long long)__cvta_generic_to_global(p.gsrc + lane * K);
    const unsigned d0 = saddr(&dst[lane * K]);
    for (unsigned k = 0; k < p.rounds; ++k) {
      unsigned p1 = 0;
      if (lane == 0) {   // P1: the state before the burst
        unsigned long long t;
        asm volatile("mbarrier.arrive.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(mb) : "memory");
        p1 = pend_of(t);
        tokens++; pmin = min(pmin, p1); pmax = max(pmax, p1); pbad += (p1 == 0 || p1 > pmaxok);
        if ((unsigned)(t >> 63) != (k & 1)) myearly++;
      }
      __syncwarp();
      if (ISSW || lane == 0) {
        // a rolled loop with a runtime trip count (p.kp = K): unrolled, ptxas merges consecutive pairs into one
#pragma unroll 1
        for (unsigned j = 0; j < p.kp; ++j) {
          asm volatile("cp.async.ca.shared.global [%0], [%1], 4;" :: "r"(d0 + 4 * j), "l"(src + 4 * j) : "memory");
          if (MD == MD_NOINC && k == cr && j == 0 && lane == 0)
            asm volatile("cp.async.mbarrier.arrive.noinc.shared::cta.b64 [%0];" :: "r"(mb) : "memory");
          else
            asm volatile("cp.async.mbarrier.arrive.shared::cta.b64 [%0];" :: "r"(mb) : "memory");
          spin(mix32(p.seed ^ (k << 8) ^ j ^ (lane << 20)) & 31);
        }
        if (MD == MD_TXLOST && k == cr && lane == 0)   // a tx-count decrement with no increment: a lost A0T1
          asm volatile("mbarrier.complete_tx.shared::cta.b64 [%0], 1;" :: "r"(mb) : "memory");
      }
      __syncwarp();
      unsigned ab = 0;
      if (lane == 0) {
        unsigned long long t;
        asm volatile("mbarrier.arrive.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(mb) : "memory");
        const unsigned pe = pend_of(t);
        tokens++; pmin = min(pmin, pe); pmax = max(pmax, pe); pbad += (pe == 0 || pe > pmaxok);
        if ((unsigned)(t >> 63) != (k & 1)) myearly++;
        else if (p1 > pe) { ovl += p1 - pe - 1; ovr += p1 - pe > 1; }
        const long long t0 = clock64();
        unsigned ok = 0;
        for (;;) {
          asm volatile("{\n\t.reg .pred q;\n\t"
                       "mbarrier.try_wait.parity.shared::cta.b64 q, [%1], %2;\n\t"
                       "selp.u32 %0, 1, 0, q;\n\t}" : "=r"(ok) : "r"(mb), "r"(k & 1) : "memory");
          if (ok || clock64() - t0 > BUDGET) break;
        }
        const unsigned g = ok ? k + 1 : (ABORT | k);
        if (!ok) stuck_round = k;
        asm volatile("fence.acq_rel.cluster;" ::: "memory");
        for (int r = CL - 1; r >= 0; --r)   // its own CTA last: (b)'s remote arrivals take longer to land
          asm volatile("st.relaxed.cluster.shared::cluster.u32 [%0], %1;" :: "r"(mapa(gow, (unsigned)r)), "r"(g) : "memory");
        ab = !ok;
      }
      ab = __shfl_sync(0xffffffffu, ab, 0);
      if (ab) break;
    }
    asm volatile("cp.async.wait_all;" ::: "memory");   // no lane exits with a copy in flight, stuck or not
  } else if (lane == 0 && ((rank == 0 && (WHO & 1)) || (rank != 0 && (WHO & 2)))) {
    // (a) or (b): M arrives per round after go
    const bool chosen = w == cw && rank == crk;
    for (unsigned k = 0; k < p.rounds; ++k) {
      unsigned g; const long long t0 = clock64();
      for (;;) {
        asm volatile("ld.acquire.cluster.shared::cta.u32 %0, [%1];" : "=r"(g) : "r"(gow) : "memory");
        if ((g & ABORT) || g >= k) break;
        if (clock64() - t0 > GOBUDGET) { g = ABORT; atomicAdd(&harness, 1u); break; }
      }
      if (g & ABORT) break;
      unsigned n = M;
      if (chosen && k == cr) n = MD == MD_SKIP ? M - 1 : MD == MD_DUP ? M + 1 : M;
      for (unsigned j = 0; j < n; ++j) {
        const unsigned h = mix32(p.seed ^ (k * 0x85EBCA77u) ^ (tid * 0x27d4eb2fu) ^ (rank << 7) ^ (j << 20) ^ cl);
        spin((h >> 4) & 511);
        if (rank == 0) {
          const unsigned long long t = arrive_l<S>(mb, h);
          const unsigned pe = pend_of(t);
          tokens++; pmin = min(pmin, pe); pmax = max(pmax, pe); pbad += (pe == 0 || pe > pmaxok);
          if ((unsigned)(t >> 63) != (k & 1)) myearly++;
        } else {
          arrive_r<S>(rmb, h);
        }
      }
    }
  }
  if (myearly) atomicAdd(&early, myearly);
  if (tokens) {
    atomicAdd(&p.res->tokens, (unsigned long long)tokens);
    atomicMin(&p.res->pend_min, pmin); atomicMax(&p.res->pend_max, pmax);
    atomicAdd(&p.res->pend_bad, (unsigned long long)pbad);
    atomicAdd(&p.res->overlap, (unsigned long long)ovl);
    atomicAdd(&p.res->overlap_rounds, (unsigned long long)ovr);
  }
  __syncthreads();
  cluster_sync();   // every arrive of every CTA has been made; no remote access after this
  if (rank != 0 && tid == 0 && harness) atomicAdd(&p.res->harness, (unsigned long long)harness);
  if (rank == 0 && tid == 0) {
    const bool st = stuck_round != 0xffffffffu;
    unsigned dr = 0, tx = 0;
    if (!st) {
      // the next phase: one token arrive reads its pending arrival count (must be E); then E - 1 more arrivals must
      // complete it at once (a nonzero tx-count, as a lost or doubled A0T1 increment would leave, holds it)
      asm volatile("cp.async.wait_all;" ::: "memory");
      spin(20000);
      unsigned long long t;
      asm volatile("mbarrier.arrive.shared::cta.b64 %0, [%1];" : "=l"(t) : "r"(mb) : "memory");
      dr = pend_of(t) != E || (unsigned)(t >> 63) != (p.rounds & 1);
      if (!dr) {
        asm volatile("mbarrier.arrive.shared::cta.b64 _, [%0], %1;" :: "r"(mb), "r"(E - 1) : "memory");
        unsigned ok = 0; const long long t0 = clock64();
        for (;;) {
          asm volatile("{\n\t.reg .pred q;\n\t"
                       "mbarrier.try_wait.parity.shared::cta.b64 q, [%1], %2;\n\t"
                       "selp.u32 %0, 1, 0, q;\n\t}" : "=r"(ok) : "r"(mb), "r"(p.rounds & 1) : "memory");
          if (ok || clock64() - t0 > (1ll << 22)) break;
        }
        tx = !ok;
      }
    }
    const unsigned done = st ? stuck_round : p.rounds;
    atomicAdd(&p.res->rounds, (unsigned long long)done);
    atomicAdd(&p.res->updates, (unsigned long long)done * (2ull * K * (ISSW ? 32 : 1) + E));   // pairs count twice
    atomicAdd(&p.res->stuck, (unsigned long long)st);
    atomicAdd(&p.res->early, (unsigned long long)early);
    atomicAdd(&p.res->drift, (unsigned long long)dr);
    atomicAdd(&p.res->txdebt, (unsigned long long)tx);
    atomicAdd(&p.res->harness, (unsigned long long)harness);
    if (MD != MD_Q) {
      bool hit, other;
      if (MD == MD_SKIP) { hit = st && stuck_round == cr; other = early || (st && stuck_round != cr); }
      else if (MD == MD_TXLOST) { hit = (st && stuck_round >= cr) || early || dr || tx; other = st && stuck_round < cr; }
      else { hit = !st && (early || dr || tx); other = st; }
      atomicAdd(&p.res->trials, 1ull); atomicAdd(&p.res->hit, (unsigned long long)hit);
      atomicAdd(&p.res->wrong, (unsigned long long)other);
    }
  }
}

struct Row { const char* name; void (*k)(P); int cl; int md; };
#define RQ(nm, S, WHO, ISSW, CL) Row{nm, kinc<S, WHO, ISSW, CL, MD_Q>, CL, MD_Q}
#define RQS(sn, S, WHO, wn) RQ("q_" sn "_" wn, S, WHO, 0, 2)
#define RQW(sn, S) RQS(sn, S, 1, "a"), RQS(sn, S, 2, "b"), RQS(sn, S, 3, "ab")
static const Row rows[] = {
  Row{"cal_noinc_ab", kinc<S_MIX, 3, 0, 2, MD_NOINC>, 2, MD_NOINC},
  Row{"cal_noinc_a", kinc<S_MIX, 1, 0, 2, MD_NOINC>, 2, MD_NOINC},
  Row{"cal_noinc_b", kinc<S_MIX, 2, 0, 2, MD_NOINC>, 2, MD_NOINC},
  Row{"cal_skip_ab", kinc<S_MIX, 3, 0, 2, MD_SKIP>, 2, MD_SKIP},
  Row{"cal_dup_ab", kinc<S_MIX, 3, 0, 2, MD_DUP>, 2, MD_DUP},
  Row{"cal_dup_b", kinc<S_MIX, 2, 0, 2, MD_DUP>, 2, MD_DUP},
  Row{"cal_txlost_ab", kinc<S_MIX, 3, 0, 2, MD_TXLOST>, 2, MD_TXLOST},
  Row{"cal_txlost_b", kinc<S_MIX, 2, 0, 2, MD_TXLOST>, 2, MD_TXLOST},
  RQ("q_alone", S_RELCTA, 0, 0, 2),
  RQW("relcta", S_RELCTA), RQW("rlxcta", S_RLXCTA), RQW("relcl", S_RELCL), RQW("rlxcl", S_RLXCL), RQW("mix", S_MIX),
  RQ("q_mix_ab_warp", S_MIX, 3, 1, 2),
  RQ("q_mix_ab_cl4", S_MIX, 3, 0, 4),
  RQ("q_rlxcta_b_cl4", S_RLXCTA, 2, 0, 4),
  RQ("q_mix_ab_warp_cl4", S_MIX, 3, 1, 4),
};

int main(int argc, char** argv) {
  const int L = argc > 1 ? atoi(argv[1]) : 16;
  const char* F = argc > 2 ? argv[2] : nullptr;
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  int drv = 0; cudaDriverGetVersion(&drv);
  printf("device name=\"%s\" cc=%d.%d sms=%d driver=%d rounds=%d K=%d M=%d launches=%d\n", prop.name, prop.major,
         prop.minor, prop.multiProcessorCount, drv, ROUNDS, K, M, L);
  for (const Row& r : rows) CK(cudaFuncSetAttribute(r.k, cudaFuncAttributeNonPortableClusterSizeAllowed, 0));
  unsigned* gsrc; CK(cudaMalloc(&gsrc, 32 * K * 4)); CK(cudaMemset(gsrc, 0x5a, 32 * K * 4));
  Res* res; CK(cudaMalloc(&res, sizeof(Res)));
  const int sms = prop.multiProcessorCount;
  for (const Row& r : rows) {
    if (F && !strstr(r.name, F)) continue;
    Res z{}; z.pend_min = 0xffffffffu;
    CK(cudaMemcpy(res, &z, sizeof(Res), cudaMemcpyHostToDevice));
    const int ctas = (sms * 4 / r.cl) * r.cl;
    for (int l = 0; l < L; ++l) {
      P p{res, gsrc, ROUNDS, 0x9E3779B9u * (unsigned)(l + 1) + 0x632BE5ABu, K};
      cudaLaunchConfig_t cfg{}; cfg.gridDim = dim3(ctas); cfg.blockDim = dim3(TPB); cfg.dynamicSmemBytes = 0;
      cudaLaunchAttribute at[1]; at[0].id = cudaLaunchAttributeClusterDimension;
      at[0].val.clusterDim.x = r.cl; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
      cfg.attrs = at; cfg.numAttrs = 1;
      cudaEvent_t ev; CK(cudaEventCreate(&ev));
      CK(cudaLaunchKernelEx(&cfg, r.k, p));
      CK(cudaEventRecord(ev));
      const auto t0 = std::chrono::steady_clock::now();
      for (;;) {
        cudaError_t e = cudaEventQuery(ev);
        if (e == cudaSuccess) break;
        if (e != cudaErrorNotReady) { printf("row %s ERROR launch=%d %s: %s\n", r.name, l, cudaGetErrorName(e), cudaGetErrorString(e)); fflush(stdout); std::exit(2); }
        if (std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count() > 60.0) {
          printf("row %s HANG launch=%d\n", r.name, l); fflush(stdout); _exit(3);
        }
        std::this_thread::sleep_for(std::chrono::microseconds(200));
      }
      CK(cudaEventDestroy(ev));
    }
    Res h; CK(cudaMemcpy(&h, res, sizeof(Res), cudaMemcpyDeviceToHost));
    printf("row %s cl=%d ctas=%d launches=%d rounds=%llu updates=%llu stuck=%llu early=%llu drift=%llu txdebt=%llu "
           "tokens=%llu pend_min=%u pend_max=%u pend_bad=%llu harness=%llu overlap=%llu overlap_rounds=%llu", r.name, r.cl,
           ctas, L, h.rounds, h.updates, h.stuck, h.early, h.drift, h.txdebt, h.tokens, h.pend_min, h.pend_max, h.pend_bad,
           h.harness, h.overlap, h.overlap_rounds);
    if (r.md != MD_Q) printf(" trials=%llu hit=%llu wrong=%llu", h.trials, h.hit, h.wrong);
    printf("\n"); fflush(stdout);
  }
  return 0;
}
