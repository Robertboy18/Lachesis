// Blackwell stage 2-3 gate, item 11.3 (BLACKWELL-STAGE23-pairs-clc.md): where tcgen05.mma.cta_group::2.kind::f16
// reads A and B and writes its f32 accumulator D in each CTA of a CTA pair, on a B300.
// Version 2 (Oct 17, 16:0x): modes 0-6 as version 1 (pair_mma_layout.v1.cu); modes 7-11 added for the critic's gaps.
// One cluster of 2 CTAs (ranks 0 = even, 1 = odd), 128 threads each. Each CTA:
//   - allocates 512 TMEM columns with tcgen05.alloc.cta_group::2 (FA4's spelling, K2:703) and fills them with a sentinel;
//   - writes its own half of A (M/2 rows) and of B (N/2 columns) into its shared memory at the same offsets, or, for the
//     [a-tmem] form, its A half into its own TMEM by Step.tcTmemACell (Layout D: local row r at lane r, column a + k/2,
//     low half for even k);
//   - A row with local index r in CTA c is labelled i = c*M/2 + r; B column with local index n in CTA c is labelled
//     j = c*N/2 + n. One-MMA modes: A[r][k0] = i, A[r][k1] = 1, B[n][k0] = 1, B[n][k1] = 256 j, other K entries 0,
//     so D = i + 256 j. Chained modes (8 MMAs over K = 128, FA4's forms): in K slice s (k = 16 s + t), A = (s+1) i at
//     t = 3s mod 16 and (s+1) at t = 3s+7 mod 16, B = 1 and 256 j there, so slice s adds (s+1)(i + 256 j) and
//     D = 36 (i + 256 j): a slice read from the wrong place, or dropped, breaks the multiple or the label.
//   - shared memory outside the operand cells holds a decoy 0.25, so a misread gives a non-integer.
// The issuer CTA's thread 0 issues the pair MMA(s) and commits with
// tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [bar], 3 (FA4's form, K2:869),
// arriving on the barrier at the same offset in both CTAs. Each CTA waits on its own barrier (bounded), then reads every
// lane and column of its TMEM with tcgen05.ld.32x32b.x8 (B300 map: thread l of warp w, register j <- lane 32w + l,
// column + j; out1.txt).
// The host checks each CTA against a predicted placement:
//   M = 256 (Layout A), proposed = 1-CTA Layout D on the CTA's half: CTA c, lane L, column d + n holds D[128c + L][n];
//   M = 128 (Layout B), CUTLASS's 2SM "2x2" atom (mma_traits_sm100_frag.hpp, M_MMA = 64): CTA c, lane m + 64 h,
//     column d + n holds D[64c + m][n + h N/2], for m < 64, h in {0, 1}, n < N/2.
// Modes (one per process, so a fault in one cannot spoil another):
//   0: SS, M 256, N 128, placement P1 (LBO 128, SBO 256, k0 0, k1 1, A at +0, B at +4096), D at column 0, issuer even;
//   1: SS, M 256, N 128, placement P2 (LBO 256, SBO 512, k0 5, k1 12, A at +17408, B at +26624), D at column 256;
//   2: TS ([a-tmem]), M 256, N 128, A at TMEM column 256 of each CTA, B by P2, D at column 0;
//   3: SS, M 128, N 128, P1, D at column 0 (Layout B);
//   4: SS, M 256, N 256, P1, D at column 0;
//   5: SS, M 256, N 128, P2, D at column 128, two MMAs (second accumulates): D = 2 (i + 256 j);
//   6: SS, M 256, N 128, P1, D at column 128, issued by the odd CTA (PTX: "a single thread from the CTA-Pair");
//   7: FA4's PV form (K2:1016-1050): idesc 0x10210010 (N-major B), A in TMEM at column 64 through [a], [a + 0x8], ...,
//      [a + 0x38] (literal immediates), B N-major 128B-swizzled (V tile: 128 K rows x 64 N per CTA, 128 B per K row),
//      descriptor lo = (addr >> 4) & 16320, hi 0x40004040, lo + 0x80 per K slice, D at column 256, 8 chained MMAs;
//   8: FA4's QK form (K2:705-861): idesc 0x10200010, A (128 rows x K 128 per CTA) and B (64 rows x K 128 per CTA)
//      K-major 128B-swizzled in two 64-element K blocks, descriptors lo = ((addr >> 4) & 16320) | 65536, hi 0x40004040,
//      slices at lo + 0, 2, 4, 6, then + 0x400 (A) / + 0x200 (B) + 0, 2, 4, 6; D at column 0, 8 chained MMAs;
//   9: SS, M 128, N 64, P1, D at column 0 (Layout B);
//  10: SS, M 128, N 256, P1, D at column 0 (Layout B);
//  11: SS, M 256, N 256, P1, D at column 256.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <cuda_runtime.h>
#include <cuda_fp16.h>

#define NCOLS 512
#define SENT 0xDEADBEEFu
#define SMEM_BYTES 49152
#define DECOY_F16 0x3400u   // 0.25
#define DESC_HI_FA4 0x40004040u   // SBO 1024 B, fixed 0b001 at bit 46, swizzle 2 = 128B (bits 61-63)

struct Params {
  uint32_t ts, M, N, lbo, sbo, k0, k1, aoff, boff, dcol, acol, issuer, nmma, chain, swz, tB;
  // swz: 0 canonical K-major without swizzle (LBO/SBO above); 1 FA4 QK (A, B K-major SW128); 2 FA4 PV (B N-major SW128)
};

__device__ __forceinline__ uint32_t off(uint32_t r, uint32_t k, uint32_t lbo, uint32_t sbo) {
  return (r % 8) * 16 + (r / 8) * sbo + (k % 8) * 2 + (k / 8) * lbo;   // bytes, (row r, k): PTX 9.7.18.3.3 canonical
}
__device__ __forceinline__ uint32_t sw128(uint32_t pre) { return pre ^ (((pre >> 7) & 7u) << 4); }   // Swizzle<3,4,3> on bytes
__device__ __forceinline__ uint64_t enc(uint32_t x) { return (uint64_t)((x & 0x3FFFF) >> 4); }
__device__ __forceinline__ uint64_t sdesc(uint32_t addr, uint32_t lbo, uint32_t sbo) {
  return enc(addr) | (enc(lbo) << 16) | (enc(sbo) << 32) | (1ull << 46);   // PTX Table 49, no swizzle, base offset 0
}
__device__ __forceinline__ uint64_t desc64(uint32_t lo, uint32_t hi) { return (uint64_t)lo | ((uint64_t)hi << 32); }
__device__ __forceinline__ uint32_t h16(float v) { return (uint32_t)__half_as_ushort(__float2half_rn(v)); }
__device__ __forceinline__ void cluster_sync() {
  asm volatile("barrier.cluster.arrive.release;\n\tbarrier.cluster.wait.acquire;" ::: "memory");
}
__device__ __forceinline__ float aval(const Params& p, uint32_t i, uint32_t k) {
  if (!p.chain) return k == p.k0 ? (float)i : k == p.k1 ? 1.0f : 0.0f;
  uint32_t s = k / 16, t = k % 16;
  return t == (3 * s) % 16 ? (float)((s + 1) * i) : t == (3 * s + 7) % 16 ? (float)(s + 1) : 0.0f;
}
__device__ __forceinline__ float bval(const Params& p, uint32_t j, uint32_t k) {
  if (!p.chain) return k == p.k0 ? 1.0f : k == p.k1 ? 256.0f * (float)j : 0.0f;
  uint32_t s = k / 16, t = k % 16;
  return t == (3 * s) % 16 ? 1.0f : t == (3 * s + 7) % 16 ? 256.0f * (float)j : 0.0f;
}
__device__ __forceinline__ void mma_ss(uint32_t d, uint64_t da, uint64_t db, uint32_t idesc, uint32_t acc) {
  asm volatile("{ .reg .pred p; setp.ne.b32 p, %4, 0;\n\t"
               "tcgen05.mma.cta_group::2.kind::f16 [%0], %1, %2, %3, p; }"
               :: "r"(d), "l"(da), "l"(db), "r"(idesc), "r"(acc) : "memory");
}
__device__ __forceinline__ void mma_ts(uint32_t d, uint32_t a, uint64_t db, uint32_t idesc, uint32_t acc) {
  asm volatile("{ .reg .pred p; setp.ne.b32 p, %4, 0;\n\t"
               "tcgen05.mma.cta_group::2.kind::f16 [%0], [%1], %2, %3, p; }"
               :: "r"(d), "r"(a), "l"(db), "r"(idesc), "r"(acc) : "memory");
}
// FA4's literal immediate spellings, [tmem_a + 0x8] ... [tmem_a + 0x38] (K2:1026-1050).
#define MMA_TS_IMM(IMM)                                                                  \
  asm volatile("{ .reg .pred p; setp.ne.b32 p, %4, 0;\n\t"                               \
               "tcgen05.mma.cta_group::2.kind::f16 [%0], [%1 + " #IMM "], %2, %3, p; }" \
               :: "r"(d), "r"(a), "l"(db), "r"(idesc), "r"(acc) : "memory")
__device__ __forceinline__ void mma_ts_slice(uint32_t t, uint32_t d, uint32_t a, uint64_t db, uint32_t idesc, uint32_t acc) {
  switch (t) {
    case 0: mma_ts(d, a, db, idesc, acc); break;
    case 1: MMA_TS_IMM(0x8); break;
    case 2: MMA_TS_IMM(0x10); break;
    case 3: MMA_TS_IMM(0x18); break;
    case 4: MMA_TS_IMM(0x20); break;
    case 5: MMA_TS_IMM(0x28); break;
    case 6: MMA_TS_IMM(0x30); break;
    default: MMA_TS_IMM(0x38); break;
  }
}

__global__ void __cluster_dims__(2, 1, 1) __launch_bounds__(128)
kernel(Params p, uint32_t* raw, uint32_t* aexp, uint32_t* info) {
  extern __shared__ unsigned char dsm[];
  __shared__ __align__(8) uint64_t bar;
  __shared__ uint32_t tbase;
  const uint32_t tid = threadIdx.x, warp = tid / 32;
  uint32_t rank, smid;
  asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  asm volatile("mov.u32 %0, %%smid;" : "=r"(smid));
  const uint32_t s_dsm = (uint32_t)__cvta_generic_to_shared(dsm);
  unsigned char* buf = dsm + ((1024u - (s_dsm & 1023u)) & 1023u);   // 1024-aligned (128B-swizzle atoms, FA4's & 16320)
  cluster_sync();   // the peer CTA is running before any pair collective (S:41554-41555)

  if (warp == 0) {
    uint32_t dst = (uint32_t)__cvta_generic_to_shared(&tbase);
    asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], %1;" :: "r"(dst), "n"(NCOLS));
    asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;");
  }
  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;");
  const uint32_t base = tbase;
  if (tid == 0) { info[rank * 8 + 0] = base; info[rank * 8 + 2] = smid; info[rank * 8 + 4] = (uint32_t)__cvta_generic_to_shared(buf); }
  const uint32_t quarter = base + ((32u * warp) << 16);

  for (uint32_t c0 = 0; c0 < NCOLS; c0 += 8)
    asm volatile("tcgen05.st.sync.aligned.32x32b.x8.b32 [%0], {%1,%1,%1,%1,%1,%1,%1,%1};"
                 :: "r"(quarter + c0), "r"(SENT) : "memory");
  asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");

  for (uint32_t e = tid; e < SMEM_BYTES / 2; e += 128) ((unsigned short*)buf)[e] = (unsigned short)DECOY_F16;
  __syncthreads();
  const uint32_t Mh = p.M / 2, Nh = p.N / 2, K = p.chain ? 16 * p.nmma : 16;
  if (!p.ts) {
    for (uint32_t e = tid; e < Mh * K; e += 128) {
      uint32_t r = e / K, k = e % K;
      uint32_t o = p.swz == 1 ? p.aoff + (k / 64) * (Mh * 128) + sw128(r * 128 + (k % 64) * 2)
                              : p.aoff + off(r, k, p.lbo, p.sbo);
      *(unsigned short*)(buf + o) = (unsigned short)h16(aval(p, rank * Mh + r, k));
    }
  } else {
    // A in this CTA's TMEM by tcTmemACell (Layout D): local row r = tid at lane r, column acol + k/2, low half for even k.
    for (uint32_t s = 0; s < K / 16; ++s) {
      uint32_t v[8];
      for (uint32_t j = 0; j < 8; ++j) {
        v[j] = h16(aval(p, rank * Mh + tid, 16 * s + 2 * j)) | (h16(aval(p, rank * Mh + tid, 16 * s + 2 * j + 1)) << 16);
        aexp[(rank * 128 + tid) * 64 + 8 * s + j] = v[j];
      }
      asm volatile("tcgen05.st.sync.aligned.32x32b.x8.b32 [%0], {%1,%2,%3,%4,%5,%6,%7,%8};"
                   :: "r"(quarter + p.acol + 8 * s), "r"(v[0]), "r"(v[1]), "r"(v[2]), "r"(v[3]), "r"(v[4]), "r"(v[5]),
                      "r"(v[6]), "r"(v[7]) : "memory");
    }
    asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  }
  for (uint32_t e = tid; e < Nh * K; e += 128) {
    uint32_t n = e / K, k = e % K;
    uint32_t o = p.swz == 1 ? p.boff + (k / 64) * (Nh * 128) + sw128(n * 128 + (k % 64) * 2)
               : p.swz == 2 ? p.boff + sw128(k * 128 + n * 2)   // N-major: K row k is 128 B (64 N elements)
                            : p.boff + off(n, k, p.lbo, p.sbo);
    *(unsigned short*)(buf + o) = (unsigned short)h16(bval(p, rank * Nh + n, k));
  }
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");   // generic writes -> async proxy (S:41415)
  const uint32_t barA = (uint32_t)__cvta_generic_to_shared(&bar);
  if (tid == 0) {
    asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(barA) : "memory");
    asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  }
  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  cluster_sync();   // both CTAs' operands, sentinels and barriers are in place before the pair MMA

  if (rank == p.issuer && tid == 0) {
    asm volatile("tcgen05.fence::after_thread_sync;");
    const uint32_t s = (uint32_t)__cvta_generic_to_shared(buf);
    // PTX Table 51: D f32 (bit 4), A/B f16, transpose B at bit 16, N >> 3 at bit 17, M >> 4 at bit 24.
    const uint32_t idesc = (1u << 4) | (p.tB << 16) | ((p.N >> 3) << 17) | ((p.M >> 4) << 24);
    info[rank * 8 + 3] = idesc;
    // FA4's descriptor arithmetic (K2:705-713, 795-800, 1005-1009): (addr >> 4) & 16320, | 65536 for the K-major ones.
    const uint32_t loA = (((s + p.aoff) >> 4) & 16320u) | 65536u, loBk = (((s + p.boff) >> 4) & 16320u) | 65536u;
    const uint32_t loBn = ((s + p.boff) >> 4) & 16320u;
    for (uint32_t t = 0; t < p.nmma; ++t) {
      uint64_t da = sdesc(s + p.aoff, p.lbo, p.sbo), db = sdesc(s + p.boff, p.lbo, p.sbo);
      if (p.swz == 1) {
        da = desc64(loA + 2 * (t % 4) + (t / 4) * 0x400u, DESC_HI_FA4);    // A: 128 rows x 128 B per K block = 0x400
        db = desc64(loBk + 2 * (t % 4) + (t / 4) * 0x200u, DESC_HI_FA4);   // B: 64 rows x 128 B per K block = 0x200
      } else if (p.swz == 2) {
        db = desc64(loBn + 0x80u * t, DESC_HI_FA4);                         // 16 K rows x 128 B per slice = 0x80
      }
      if (p.ts) {
        if (p.chain) mma_ts_slice(t, base + p.dcol, base + p.acol, db, idesc, t);
        else mma_ts(base + p.dcol, base + p.acol, db, idesc, t);
      } else mma_ss(base + p.dcol, da, db, idesc, t);
    }
    asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;"
                 :: "r"(barA), "h"((unsigned short)3) : "memory");
  }
  __syncwarp();
  uint32_t done = 0, spins = 0;
  while (!done && ++spins < (1u << 24))
    asm volatile("{ .reg .pred p; mbarrier.try_wait.parity.shared::cta.b64 p, [%1], %2; selp.u32 %0, 1, 0, p; }"
                 : "=r"(done) : "r"(barA), "r"(0u) : "memory");
  if (!done) atomicAdd(&info[rank * 8 + 1], 1u);
  __syncwarp();   // the loads below are .sync.aligned
  asm volatile("tcgen05.fence::after_thread_sync;");

  for (uint32_t c0 = 0; c0 < NCOLS; c0 += 8) {
    uint32_t r[8];
    asm volatile("tcgen05.ld.sync.aligned.32x32b.x8.b32 {%0,%1,%2,%3,%4,%5,%6,%7}, [%8];"
                 : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7])
                 : "r"(quarter + c0) : "memory");
    asm volatile("tcgen05.wait::ld.sync.aligned;" ::: "memory");
    for (int j = 0; j < 8; ++j) raw[(rank * 128 + tid) * NCOLS + c0 + j] = r[j];
  }

  asm volatile("tcgen05.fence::before_thread_sync;");
  __syncthreads();
  cluster_sync();   // both CTAs finished their TMEM reads before the joint dealloc (S:41456-41462)
  if (warp == 0) {
    asm volatile("tcgen05.fence::after_thread_sync;");
    asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, %1;" :: "r"(base), "n"(NCOLS));
  }
  cluster_sync();
}

// ---------------------------------------------------------------- host
struct Mode { Params p; const char* name; };
//   ts  M    N    lbo  sbo  k0 k1 aoff   boff   dcol acol iss nmma chain swz tB
static Mode modes[] = {
  {{0, 256, 128, 128, 256, 0, 1, 0, 4096, 0, 0, 0, 1, 0, 0, 0},         "SS M256 N128 P1 (LBO 128 SBO 256 k 0,1 A+0 B+4096) D col 0, even issues"},
  {{0, 256, 128, 256, 512, 5, 12, 17408, 26624, 256, 0, 0, 1, 0, 0, 0}, "SS M256 N128 P2 (LBO 256 SBO 512 k 5,12 A+17408 B+26624) D col 256, even issues"},
  {{1, 256, 128, 256, 512, 5, 12, 0, 26624, 0, 256, 0, 1, 0, 0, 0},     "TS M256 N128 A in TMEM col 256, B by P2, D col 0, even issues"},
  {{0, 128, 128, 128, 256, 0, 1, 0, 4096, 0, 0, 0, 1, 0, 0, 0},         "SS M128 N128 P1 D col 0 (Layout B), even issues"},
  {{0, 256, 256, 128, 256, 0, 1, 0, 4096, 0, 0, 0, 1, 0, 0, 0},         "SS M256 N256 P1 D col 0, even issues"},
  {{0, 256, 128, 256, 512, 5, 12, 17408, 26624, 128, 0, 0, 2, 0, 0, 0}, "SS M256 N128 P2 D col 128, two MMAs (accumulate), even issues"},
  {{0, 256, 128, 128, 256, 0, 1, 0, 4096, 128, 0, 1, 1, 0, 0, 0},       "SS M256 N128 P1 D col 128, ODD CTA issues"},
  {{1, 256, 128, 0, 0, 0, 0, 0, 0, 256, 64, 0, 8, 1, 2, 1},             "FA4 PV: TS idesc 0x10210010, A TMEM col 64 [a],[a + 0x8]..[a + 0x38], B N-major SW128 +0x80/slice, D col 256"},
  {{0, 256, 128, 0, 0, 0, 0, 0, 32768, 0, 0, 0, 8, 1, 1, 0},            "FA4 QK: SS idesc 0x10200010, A and B K-major SW128 (lo|65536, hi 0x40004040, +0,2,4,6,+0x400/+0x200), D col 0"},
  {{0, 128, 64, 128, 256, 0, 1, 0, 4096, 0, 0, 0, 1, 0, 0, 0},          "SS M128 N64 P1 D col 0 (Layout B), even issues"},
  {{0, 128, 256, 128, 256, 0, 1, 0, 4096, 0, 0, 0, 1, 0, 0, 0},         "SS M128 N256 P1 D col 0 (Layout B), even issues"},
  {{0, 256, 256, 128, 256, 0, 1, 0, 4096, 256, 0, 0, 1, 0, 0, 0},       "SS M256 N256 P1 D col 256, even issues"},
};

static int decode(uint32_t x, int scale, int* i, int* j) {
  if (x == SENT) return -1;
  float f; memcpy(&f, &x, 4);
  f /= (float)scale;
  if (!(f >= 0 && f < 65536) || f != floorf(f)) return -2;
  int v = (int)f; *i = v % 256; *j = v / 256; return 0;
}
static bool predict(const Params& p, int c, int L, int col, int* i, int* j) {
  int rel = col - (int)p.dcol;
  if (p.M == 256) { if (rel < 0 || rel >= (int)p.N) return false; *i = 128 * c + L; *j = rel; return true; }
  int Nh = p.N / 2;
  if (rel < 0 || rel >= Nh) return false;
  *i = 64 * c + L % 64; *j = rel + Nh * (L / 64); return true;
}
static int aCols(const Params& p) { return p.ts ? (p.chain ? 8 * (int)p.nmma : 8) : 0; }
static bool inA(const Params& p, int col) { return p.ts && col >= (int)p.acol && col < (int)p.acol + aCols(p); }

int main(int argc, char** argv) {
  int mi = argc > 1 ? atoi(argv[1]) : 0;
  if (mi < 0 || mi >= (int)(sizeof modes / sizeof modes[0])) { printf("bad mode\n"); return 2; }
  const Params p = modes[mi].p;
  const int scale = p.chain ? 36 : (int)p.nmma;
  cudaDeviceProp prop; cudaGetDeviceProperties(&prop, 0);
  printf("device %s, cc %d.%d\nmode %d: %s\n", prop.name, prop.major, prop.minor, mi, modes[mi].name);
  uint32_t *raw, *aexp, *info;
  cudaMallocManaged(&raw, 2 * 128 * NCOLS * 4); cudaMallocManaged(&aexp, 2 * 128 * 64 * 4); cudaMallocManaged(&info, 16 * 4);
  memset(raw, 0x5A, 2 * 128 * NCOLS * 4); memset(aexp, 0, 2 * 128 * 64 * 4); memset(info, 0, 16 * 4);
  const int dyn = SMEM_BYTES + 1024;
  cudaError_t e = cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, dyn);
  if (e == cudaSuccess) { kernel<<<2, 128, dyn>>>(p, raw, aexp, info); e = cudaGetLastError(); }
  if (e == cudaSuccess) e = cudaDeviceSynchronize();
  if (e != cudaSuccess) { printf("CUDA error: %s\nVERDICT mode %d FAULT\n", cudaGetErrorString(e), mi); return 1; }
  printf("CTA 0: tmem base %08x, SM %u, smem tile base %05x, timed-out threads %u; CTA 1: tmem base %08x, SM %u, smem tile base %05x, "
         "timed-out threads %u; idesc %08x\n", info[0], info[2], info[4], info[1], info[8], info[10], info[12], info[9],
         info[p.issuer * 8 + 3]);

  const int M = p.M, N = p.N;
  static int seen[256][256];
  memset(seen, 0, sizeof seen);
  int match = 0, mism = 0, extra = 0, junk = 0, aok = 0, abad = 0, oor = 0;
  int fromA[2][2] = {{0, 0}, {0, 0}}, fromB[2][2] = {{0, 0}, {0, 0}};
  for (int c = 0; c < 2; ++c)
    for (int L = 0; L < 128; ++L)
      for (int col = 0; col < NCOLS; ++col) {
        uint32_t x = raw[(c * 128 + L) * NCOLS + col];
        if (inA(p, col)) { if (x == aexp[(c * 128 + L) * 64 + col - p.acol]) ++aok; else ++abad; continue; }
        int i, j, pi, pj, k = decode(x, scale, &i, &j);
        bool pr = predict(p, c, L, col, &pi, &pj);
        if (k == -2) ++junk;
        if (k == 0) {
          if (i < M && j < N) { ++seen[i][j]; ++fromA[c][i / (M / 2)]; ++fromB[c][j / (N / 2)]; } else ++oor;
        }
        if (pr) {
          if (k == 0 && i == pi && j == pj) ++match;
          else { if (mism++ < 12) printf("  MISMATCH CTA %d lane %d col %d: %08x, predicted D[%d][%d]\n", c, L, col, x, pi, pj); }
        } else if (k != -1) {
          if (extra++ < 12) printf("  EXTRA CTA %d lane %d col %d: %08x\n", c, L, col, x);
        }
      }
  int missing = 0, dup = 0;
  for (int i = 0; i < M; ++i) for (int j = 0; j < N; ++j) { if (!seen[i][j]) ++missing; if (seen[i][j] > 1) ++dup; }
  printf("== predicted placement (%s): %d of %d cells match, %d mismatch, %d extra non-sentinel cells, %d junk, %d out of range\n",
         M == 256 ? "Layout D on each CTA's half: CTA c lane L col d+n = D[128c+L][n]"
                  : "CUTLASS 2x2: CTA c lane m+64h col d+n = D[64c+m][n+hN/2]",
         match, M * N, mism, extra, junk, oor);
  printf("== full %dx%d product over both CTAs (cell value / %d): %d cells missing, %d duplicated\n", M, N, scale, missing, dup);
  if (p.ts) printf("== A region (TMEM cols %u..%u, both CTAs): %d cells unchanged, %d changed\n", p.acol, p.acol + aCols(p) - 1, aok, abad);
  for (int c = 0; c < 2; ++c)
    printf("== CTA %d TMEM holds: A rows from CTA0 %d, from CTA1 %d cells; B columns from CTA0 %d, from CTA1 %d cells\n",
           c, fromA[c][0], fromA[c][1], fromB[c][0], fromB[c][1]);
  const int sample[] = {0, 1, 2, 15, 16, 31, 32, 33, 63, 64, 65, 95, 96, 126, 127};
  for (int c = 0; c < 2; ++c)
    for (int L : sample) {
      int n = 0, i0 = -1, iMix = 0, jmin = 1 << 30, jmax = -1, cmin = 1 << 30, cmax = -1, o0 = 1 << 30, oMix = 0;
      for (int col = 0; col < NCOLS; ++col) {
        int i, j;
        if (inA(p, col) || decode(raw[(c * 128 + L) * NCOLS + col], scale, &i, &j) != 0) continue;
        ++n; if (i0 < 0) i0 = i; else if (i != i0) iMix = 1;
        if (j < jmin) jmin = j; if (j > jmax) jmax = j;
        if (col < cmin) cmin = col; if (col > cmax) cmax = col;
        int o = col - (int)p.dcol - j; if (o0 == (1 << 30)) o0 = o; else if (o != o0) oMix = 1;
      }
      if (n) printf("   CTA %d lane %3d: %3d cells, cols %d..%d, row %d%s, j %d..%d, (col - d) - j = %d%s\n", c, L, n, cmin, cmax,
                    i0, iMix ? " (MIXED)" : "", jmin, jmax, o0, oMix ? " (MIXED)" : "");
      else printf("   CTA %d lane %3d: no product cells\n", c, L);
    }
  bool ok = match == M * N && mism == 0 && extra == 0 && junk == 0 && oor == 0 && missing == 0 && dup == 0 &&
            info[1] == 0 && info[9] == 0 && abad == 0;
  printf("VERDICT mode %d %s\n", mi, ok ? "PASS (prediction holds in both CTAs, complete product)" : "CHECK");
  char fn[64]; snprintf(fn, sizeof fn, "raw_m%d.txt", mi);
  FILE* f = fopen(fn, "w");
  fprintf(f, "# mode %d: %s\n# columns: cta lane col value(hex), every non-sentinel cell; sentinel %08x\n", mi, modes[mi].name, SENT);
  for (int c = 0; c < 2; ++c)
    for (int L = 0; L < 128; ++L)
      for (int col = 0; col < NCOLS; ++col) {
        uint32_t x = raw[(c * 128 + L) * NCOLS + col];
        if (x != SENT) fprintf(f, "%d %d %d %08x\n", c, L, col, x);
      }
  fclose(f);
  return 0;
}
