// cp-warpx4: where tcgen05.cp.32x128b.warpx4 puts each shared-memory word in Tensor Memory (README.md).
// One cluster of two CTAs, 128 threads each. Every word of each CTA's dynamic shared memory holds the label
// rank<<20 | its byte offset from that CTA's dynamic shared base (on the B300, cvta.to.shared gives rank 1 addresses
// with bit 24 set, so absolute addresses would alias the rank field); every Tensor Memory word is preset to SENT. One thread of the issuing CTA
// copies at column `col` with a production descriptor and commits; every warp then reads all its lanes and all
// 512 columns. The host maps every word back to (source CTA, source address) or SENT, prints the map compactly,
// and checks it against the reading: one copy per warp quarter w, source row r at lane 32w + r, row r's four words
// at columns col..col+3 from S + (r%8)*16 + (r/8)*SBO (PTX's no-swizzle K-major canonical layout, one 16-byte
// column), in each CTA the copy reaches (both for cta_group::2, the issuer's for cta_group::1), SENT elsewhere.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <chrono>
#include <thread>
#include <vector>
#include <unistd.h>
#include <cuda_runtime.h>

#define NCOLS 512u
#define SENT 0xDEADBEEFu
#define WAIT_NS 2000000000ull   // every mbarrier wait gives up after 2 s (globaltimer)
#define HOST_WAIT_S 20          // the host abandons a launch after 20 s

// The production descriptors' constant bits, as the kernels `or` them onto the encoded start address:
// version bit 46, SBO 128 (field 8 at bit 32), LBO 0 (DeepGEMM) or 16 (FlashInfer, field 1 at bit 16).
#define DESC_DG 70403103916032ull
#define DESC_FI 70403103981568ull
static_assert(DESC_DG == ((1ull << 46) | ((128ull >> 4) << 32)), "DeepGEMM's descriptor constant");
static_assert(DESC_FI == (DESC_DG | ((16ull >> 4) << 16)), "FlashInfer's descriptor constant");

struct Mode {
  const char* name;
  int group;              // cta_group::1 or ::2 (one kernel each)
  uint32_t issuer;        // rank whose thread 0 issues the copy and its commit
  uint64_t desc_hi;       // DESC_DG or DESC_FI
  uint32_t sbo;           // the SBO desc_hi encodes, for the reading
  uint32_t soff;          // start address = (1024-aligned dynamic shared base) + soff, 512-aligned as the kernels'
  uint32_t col;           // Tensor Memory column of the copy, lane 0
};
// DeepGEMM: start 512-aligned (it masks with 0x3FE0), columns 256 and 260; FlashInfer: start 1024-aligned
// (0x3FC0), columns base+464..508. Offsets 205312 = 204800 + 512 and 197632 are the kernels' own.
static const Mode MODES[] = {
  {"g2-dg-r0", 2, 0, DESC_DG, 128, 205312, 260},
  {"g2-dg-r1", 2, 1, DESC_DG, 128, 205312, 260},
  {"g2-fi-r0", 2, 0, DESC_FI, 128, 197632, 464},
  {"g2-fi-r1", 2, 1, DESC_FI, 128, 197632, 464},
  {"g1-dg",    1, 0, DESC_DG, 128, 205312, 260},
  {"g1-fi",    1, 0, DESC_FI, 128, 197632, 464},
};
#define NMODES (int)(sizeof(MODES) / sizeof(MODES[0]))

// info, 16 words per rank
enum { I_BASE = 0, I_TIMEOUT, I_LABELBAD, I_LO, I_HI, I_BUF, I_S, I_DESCLO, I_DESCHI, I_DONE };

__device__ __forceinline__ uint64_t gtime() {
  uint64_t t; asm volatile("mov.u64 %0, %%globaltimer;" : "=l"(t)); return t;
}
__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive.release;\n\tbarrier.cluster.wait.acquire;" ::: "memory");
}

template <int G>
__global__ void __cluster_dims__(2, 1, 1) __launch_bounds__(128)
cpk(uint32_t issuer, uint64_t desc_hi, uint32_t soff, uint32_t col, uint32_t dyn, uint32_t* raw, uint32_t* info) {
  extern __shared__ __align__(16) uint32_t dsm[];
  __shared__ __align__(8) uint64_t bar;
  __shared__ uint32_t tbase;
  const uint32_t tid = threadIdx.x, warp = tid / 32;
  uint32_t rank; asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  uint32_t* inf = info + rank * 16;
  const uint32_t lo = (uint32_t)__cvta_generic_to_shared(dsm), hi = lo + dyn;
  const uint32_t S = ((lo + 1023u) & ~1023u) + soff;
  const uint32_t barA = (uint32_t)__cvta_generic_to_shared(&bar);
  cluster_sync();   // the peer is running before the paired allocation

  // label every dynamic shared word with its CTA and address; make the labels visible to the async proxy
  for (uint32_t i = tid; i < dyn / 4; i += 128) dsm[i] = (rank << 20) | (4u * i);
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  if (tid == 0) {
    inf[I_LO] = lo; inf[I_HI] = hi; inf[I_BUF] = (lo + 1023u) & ~1023u; inf[I_S] = S;
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(barA) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }

  if (warp == 0) {
    const uint32_t dst = (uint32_t)__cvta_generic_to_shared(&tbase);
    if constexpr (G == 2) {
      asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(dst), "n"(NCOLS));
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;");
    } else {
      asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(dst), "n"(NCOLS));
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;");
    }
  }
  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;");
  const uint32_t base = tbase;
  if (tid == 0) inf[I_BASE] = base;
  const uint32_t quarter = base + ((32u * warp) << 16);

  // preset every word this warp can reach to the sentinel
  for (uint32_t c0 = 0; c0 < NCOLS; c0 += 8)
    asm volatile("tcgen05.st.sync.aligned.32x32b.x8.b32 [%0], {%1,%1,%1,%1,%1,%1,%1,%1};"
                 :: "r"(quarter + c0), "r"(SENT) : "memory");
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  cluster_sync();   // both CTAs' labels, sentinels and barrier are in place before the copy

  if (rank == issuer && tid == 0) {
    asm volatile("tcgen05.fence::after_thread_sync;");
    const uint64_t desc = desc_hi | (uint64_t)((S >> 4) & 0x3FFFu);   // matrix-descriptor-encode(S)
    inf[I_DESCLO] = (uint32_t)desc; inf[I_DESCHI] = (uint32_t)(desc >> 32);
    if constexpr (G == 2) {
      asm volatile("tcgen05.cp.cta_group::2.32x128b.warpx4 [%0], %1;" :: "r"(base + col), "l"(desc) : "memory");
      asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;"
                   :: "r"(barA), "h"((unsigned short)3) : "memory");
    } else {
      asm volatile("tcgen05.cp.cta_group::1.32x128b.warpx4 [%0], %1;" :: "r"(base + col), "l"(desc) : "memory");
      asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];"
                   :: "r"(barA) : "memory");
    }
  }
  __syncwarp();
  // every thread of a CTA the commit signals waits on its own barrier, for at most WAIT_NS
  if (G == 2 || rank == issuer) {
    uint32_t done = 0;
    const uint64_t t0 = gtime();
    while (!done) {
      asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
                   : "=r"(done) : "r"(barA), "r"(0u) : "memory");
      if (!done && gtime() - t0 > WAIT_NS) break;
    }
    if (!done) atomicAdd(&inf[I_TIMEOUT], 1u);
  }
  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  cluster_sync();   // for cta_group::1, the peer reads only after the issuer saw the copy complete
  asm volatile("tcgen05.fence::after_thread_sync;");

  for (uint32_t c0 = 0; c0 < NCOLS; c0 += 8) {
    uint32_t r[8];
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x8.b32 {%0,%1,%2,%3,%4,%5,%6,%7}, [%8];"
                 : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7])
                 : "r"(quarter + c0) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
    for (int j = 0; j < 8; ++j) raw[(rank * 128u + tid) * NCOLS + c0 + j] = r[j];
  }
  // the labels are still in place (so every source word held its own, distinct label)
  uint32_t bad = 0;
  for (uint32_t i = tid; i < dyn / 4; i += 128) bad += dsm[i] != ((rank << 20) | (4u * i));
  if (bad) atomicAdd(&inf[I_LABELBAD], bad);

  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  cluster_sync();
  if (warp == 0) {
    asm volatile("tcgen05.fence::after_thread_sync;");
    if constexpr (G == 2)
      asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;" :: "r"(base), "n"(NCOLS));
    else
      asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, %1;" :: "r"(base), "n"(NCOLS));
  }
  cluster_sync();
  if (tid == 0) inf[I_DONE] = 1;
}

// ---------------------------------------------------------------- host
static const char* g_mode = "setup";
#define CK(x) do { cudaError_t e_ = (x); if (e_ != cudaSuccess) {                                      \
    printf("CUDA_ERROR %s: %s (line %d)\nVERDICT %s FAIL cuda\n", #x, cudaGetErrorString(e_), __LINE__, g_mode); \
    fflush(stdout); _exit(1); } } while (0)

struct Seg { uint32_t c0, len; int kind; uint32_t rank; int64_t off; uint32_t raw; };   // kind 0 label, 1 other

// A word's meaning: SENT, a label (rank, offset from that rank's dynamic shared base) inside its filled range, or "other".
static int decode(uint32_t v, const uint32_t* info, uint32_t* rk, uint32_t* addr) {
  if (v == SENT) return 2;
  *rk = v >> 20; *addr = v & 0xFFFFFu;
  if (*rk < 2 && *addr % 4 == 0 && *addr < info[*rk * 16 + I_HI] - info[*rk * 16 + I_LO]) return 0;
  return 1;
}

// Print the map: per CTA, runs of lanes whose segments share columns and source CTA, each segment's source
// offset (relative to S's offset) moving by a constant step per lane; lanes with no segment hold SENT throughout.
static void print_map(const std::vector<uint32_t>& raw, const uint32_t* info, uint32_t S) {
  for (uint32_t c = 0; c < 2; ++c) {
    std::vector<std::vector<Seg>> lanes(128);
    for (uint32_t L = 0; L < 128; ++L)
      for (uint32_t col = 0; col < NCOLS; ++col) {
        uint32_t v = raw[(c * 128 + L) * NCOLS + col], rk = 0, a = 0;
        int k = decode(v, info, &rk, &a);
        if (k == 2) continue;
        std::vector<Seg>& s = lanes[L];
        int64_t off = (int64_t)a - (int64_t)S;
        if (k == 0 && !s.empty() && s.back().kind == 0 && s.back().rank == rk && s.back().c0 + s.back().len == col &&
            s.back().off + 4 * (int64_t)s.back().len == off) { s.back().len++; continue; }
        s.push_back(Seg{col, 1, k, rk, off, v});
      }
    uint32_t L0 = 0;
    while (L0 < 128) {
      const std::vector<Seg>& a = lanes[L0];
      std::vector<int64_t> step(a.size(), 0);
      uint32_t L1 = L0;
      while (L1 + 1 < 128) {
        const std::vector<Seg>& p = lanes[L1];
        const std::vector<Seg>& n = lanes[L1 + 1];
        bool ok = n.size() == a.size();
        for (size_t i = 0; ok && i < a.size(); ++i) {
          ok = n[i].c0 == a[i].c0 && n[i].len == a[i].len && n[i].kind == a[i].kind && n[i].rank == a[i].rank &&
               (a[i].kind == 0 || n[i].raw == a[i].raw);
          if (ok && a[i].kind == 0) {
            int64_t d = n[i].off - p[i].off;
            if (L1 == L0) step[i] = d; else ok = d == step[i];
          }
        }
        if (!ok) break;
        ++L1;
      }
      printf("  cta %u lanes %3u-%3u:", c, L0, L1);
      if (a.empty()) printf(" SENT");
      for (size_t i = 0; i < a.size(); ++i) {
        if (a[i].kind == 0)
          printf(" cols %u-%u <- r%u S%+lld%+lld*(lane-%u)", a[i].c0, a[i].c0 + a[i].len - 1, a[i].rank,
                 (long long)a[i].off, (long long)step[i], L0);
        else
          printf(" col %u <- other 0x%08x", a[i].c0, a[i].raw);
      }
      printf("\n");
      L0 = L1 + 1;
    }
  }
}

// Print what the launch left and check it against the reading.
static bool judge(const Mode& m, const std::vector<uint32_t>& raw, const uint32_t* info) {
  const uint32_t words = 2 * 128 * NCOLS;
  const uint32_t S = info[I_S];
  const uint64_t desc = ((uint64_t)info[m.issuer * 16 + I_DESCHI] << 32) | info[m.issuer * 16 + I_DESCLO];
  printf("mode %s: cta_group::%d, issuer rank %u, column %u, descriptor 0x%016llx (start 0x%05x = buf+%u, LBO %llu, SBO %llu)\n",
         m.name, m.group, m.issuer, m.col, (unsigned long long)desc, S, m.soff,
         (unsigned long long)(((desc >> 16) & 0x3FFF) << 4), (unsigned long long)(((desc >> 32) & 0x3FFF) << 4));
  std::vector<const char*> why;
  for (uint32_t c = 0; c < 2; ++c) {
    const uint32_t* r = info + c * 16;
    printf("  rank %u: tmem base 0x%08x, shared labelled 0x%05x-0x%05x, S 0x%05x, wait timeouts %u, labels moved %u, done %u\n",
           c, r[I_BASE], r[I_LO], r[I_HI], r[I_S], r[I_TIMEOUT], r[I_LABELBAD], r[I_DONE]);
    if (r[I_BASE] != 0) why.push_back("tmem base not lane 0 column 0");
    if (r[I_TIMEOUT]) why.push_back("wait timed out");
    if (r[I_LABELBAD]) why.push_back("shared labels changed");
    if (r[I_DONE] != 1) why.push_back("kernel did not finish");
    if (r[I_HI] - r[I_LO] > (1u << 20)) why.push_back("labels not distinct: dynamic shared memory >= 2^20 bytes");
    if (r[I_S] - r[I_LO] != S - info[I_LO]) why.push_back("ranks' shared layouts differ");
    if (r[I_S] + 4096 > r[I_HI]) why.push_back("copy window not inside the labelled range");
  }

  // the reading
  std::vector<uint32_t> exp(words, SENT);
  for (uint32_t c = 0; c < 2; ++c) {
    if (m.group == 1 && c != m.issuer) continue;
    for (uint32_t w = 0; w < 4; ++w)
      for (uint32_t row = 0; row < 32; ++row)
        for (uint32_t j = 0; j < 4; ++j)
          exp[(c * 128 + 32 * w + row) * NCOLS + m.col + j] =
              (c << 20) | (S - info[I_LO] + (row % 8) * 16 + (row / 8) * m.sbo + 4 * j);
  }
  uint32_t cnt[2][3] = {{0}}, mism = 0;
  for (uint32_t i = 0; i < words; ++i) {
    uint32_t rk, a;
    cnt[i / (128 * NCOLS)][decode(raw[i], info, &rk, &a)]++;
    if (raw[i] != exp[i]) {
      if (mism < 16)
        printf("  mismatch cta %u lane %u col %u: got 0x%08x, reading 0x%08x\n", i / (128 * NCOLS),
               (i / NCOLS) % 128, i % NCOLS, raw[i], exp[i]);
      ++mism;
    }
  }
  for (uint32_t c = 0; c < 2; ++c)
    printf("  cta %u words: %u labelled, %u other, %u SENT\n", c, cnt[c][0], cnt[c][1], cnt[c][2]);
  printf("  map (address relative to S; step per lane):\n");
  print_map(raw, info, S - info[I_LO]);
  printf("  words differing from the reading: %u of %u\n", mism, words);
  if (mism) why.push_back("map differs from the reading");
  if (why.empty()) printf("VERDICT %s PASS\n", m.name);
  else { printf("VERDICT %s FAIL", m.name); for (const char* w : why) printf(" [%s]", w); printf("\n"); }
  fflush(stdout);
  return why.empty();
}

static bool run_mode(const Mode& m, uint32_t* d_raw, uint32_t* d_info, uint32_t dyn[3]) {
  g_mode = m.name;
  const uint32_t words = 2 * 128 * NCOLS;
  CK(cudaMemset(d_raw, 0, words * sizeof(uint32_t)));
  CK(cudaMemset(d_info, 0, 32 * sizeof(uint32_t)));
  if (m.group == 2) cpk<2><<<2, 128, dyn[2]>>>(m.issuer, m.desc_hi, m.soff, m.col, dyn[2], d_raw, d_info);
  else              cpk<1><<<2, 128, dyn[1]>>>(m.issuer, m.desc_hi, m.soff, m.col, dyn[1], d_raw, d_info);
  CK(cudaGetLastError());
  const auto t0 = std::chrono::steady_clock::now();
  for (;;) {
    cudaError_t q = cudaStreamQuery(0);
    if (q == cudaSuccess) break;
    if (q != cudaErrorNotReady) CK(q);
    if (std::chrono::steady_clock::now() - t0 > std::chrono::seconds(HOST_WAIT_S)) {
      printf("host watchdog: launch still running after %d s\nVERDICT %s FAIL timeout\n", HOST_WAIT_S, m.name);
      fflush(stdout); _exit(3);
    }
    std::this_thread::sleep_for(std::chrono::milliseconds(1));
  }
  std::vector<uint32_t> raw(words);
  uint32_t info[32];
  CK(cudaMemcpy(raw.data(), d_raw, words * sizeof(uint32_t), cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(info, d_info, sizeof(info), cudaMemcpyDeviceToHost));
  return judge(m, raw, info);
}

int main(int argc, char** argv) {
  if (argc == 2) g_mode = argv[1];
  cudaDeviceProp prop; CK(cudaGetDeviceProperties(&prop, 0));
  printf("device %s cc %d.%d\n", prop.name, prop.major, prop.minor);
  if (prop.major != 10 || prop.minor != 3) { printf("SKIP built for sm_103a (B300)\n"); return 0; }
  int optin = 0; CK(cudaDeviceGetAttribute(&optin, cudaDevAttrMaxSharedMemoryPerBlockOptin, 0));
  uint32_t dyn[3] = {0, 0, 0};
  for (int g = 1; g <= 2; ++g) {
    cudaFuncAttributes fa;
    const void* f = g == 2 ? (const void*)cpk<2> : (const void*)cpk<1>;
    CK(cudaFuncGetAttributes(&fa, f));
    dyn[g] = (uint32_t)((optin - (int)fa.sharedSizeBytes) & ~1023);   // every byte the CTA may own, labelled
    CK(cudaFuncSetAttribute(f, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)dyn[g]));
    printf("cta_group::%d kernel: %zu static + %u dynamic shared bytes (opt-in limit %d)\n", g, fa.sharedSizeBytes, dyn[g], optin);
  }
  uint32_t *d_raw, *d_info;
  CK(cudaMalloc(&d_raw, 2 * 128 * NCOLS * sizeof(uint32_t)));
  CK(cudaMalloc(&d_info, 32 * sizeof(uint32_t)));
  int fails = 0, ran = 0;
  for (int i = 0; i < NMODES; ++i) {
    bool want = argc < 2;
    for (int a = 1; a < argc; ++a) want |= strcmp(argv[a], MODES[i].name) == 0;
    if (!want) continue;
    ++ran;
    fails += !run_mode(MODES[i], d_raw, d_info, dyn);
  }
  if (!ran) {
    printf("no such mode; modes:");
    for (int i = 0; i < NMODES; ++i) printf(" %s", MODES[i].name);
    printf("\n");
    return 2;
  }
  g_mode = "teardown";
  CK(cudaFree(d_raw)); CK(cudaFree(d_info));
  return fails ? 1 : 0;
}
