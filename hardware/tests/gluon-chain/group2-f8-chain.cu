// tcgen05-group2-f8-chain: the tcgen05.mma datapath beyond T007 (cta_group::1, kind::f16, one instruction).
//  part A: kind::f16, cta_group::2 (M=256 over a CTA pair, as c70) against the same rows in cta_group::1;
//  part B: kind::f8f6f4 with e4m3 operands (K=32), the width of its alignment window and its final conversion;
//  part C: two back-to-back kind::f16 MMAs accumulating in Tensor Memory: is each instruction converted to f32 on
//          its own (MMA-Sim's block structure), and by truncation, or are chained instructions summed in one window?
// Harness: T007's (hardware/b300-2026-11-03/T007/test.cu), which passed its self-check on this B300 with variant 0.
// Build: nvcc -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a test.cu -o tcgen05-group2-f8-chain
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <climits>
#include <vector>
#include <algorithm>
#include <cuda_runtime.h>

constexpr int M = 128, N = 16, ROWB = 32;  // rows per CTA, D columns, bytes per operand row (K=16 f16 or K=32 e4m3)

__device__ __forceinline__ uint32_t smem_u32(const void* p) { return (uint32_t)__cvta_generic_to_shared(p); }

// sm100 shared-memory matrix descriptor, no swizzle, version bit 46 (PTX Table 49), as T007.
__device__ __forceinline__ uint64_t make_desc(uint32_t addr, uint32_t lbo, uint32_t sbo) {
  return (uint64_t)((addr & 0x3FFFFu) >> 4) | ((uint64_t)((lbo >> 4) & 0x3FFFu) << 16) |
         ((uint64_t)((sbo >> 4) & 0x3FFFu) << 32) | ((uint64_t)1 << 46);
}

template <int G, int KIND>
__device__ __forceinline__ void mma(uint32_t d, uint64_t a, uint64_t b, uint32_t idesc) {
  const uint32_t acc = 1u;  // enable-input-d: D = A*B + D (D preloaded with C)
  if constexpr (G == 1 && KIND == 0)
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\ttcgen05.mma.cta_group::1.kind::f16 [%0], %1, %2, %3, p;\n\t}"
                 :: "r"(d), "l"(a), "l"(b), "r"(idesc), "r"(acc) : "memory");
  else if constexpr (G == 1 && KIND == 1)
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\ttcgen05.mma.cta_group::1.kind::f8f6f4 [%0], %1, %2, %3, p;\n\t}"
                 :: "r"(d), "l"(a), "l"(b), "r"(idesc), "r"(acc) : "memory");
  else if constexpr (G == 2 && KIND == 0)
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\ttcgen05.mma.cta_group::2.kind::f16 [%0], %1, %2, %3, p;\n\t}"
                 :: "r"(d), "l"(a), "l"(b), "r"(idesc), "r"(acc) : "memory");
  else
    asm volatile("{\n\t.reg .pred p;\n\tsetp.ne.b32 p, %4, 0;\n\ttcgen05.mma.cta_group::2.kind::f8f6f4 [%0], %1, %2, %3, p;\n\t}"
                 :: "r"(d), "l"(a), "l"(b), "r"(idesc), "r"(acc) : "memory");
}

__device__ unsigned g_timeout;

// G: cta_group (2 = launched as one 2-CTA cluster; rank 0 issues for the pair). KIND: 0 kind::f16 (f16 A/B),
// 1 kind::f8f6f4 (e4m3 A/B). NMMA: back-to-back MMAs, MMA j reading operand set j. Both CTAs of a pair load the
// same A (their own M=128 rows), the same B and the same C, so a correct pair gives both CTAs the group-1 result.
// A: NMMA x M rows x 32 bytes, B: NMMA x N rows x 32 bytes (row n is column n of the product's B), C: M x N f32.
template <int G, int KIND, int NMMA>
__global__ void __launch_bounds__(128) probe(const uint8_t* A, const uint8_t* B, const float* C, float* D,
                                             uint32_t* info, int variant) {
  __shared__ __align__(1024) uint8_t sA[NMMA][M * ROWB];
  __shared__ __align__(1024) uint8_t sB[NMMA][N * ROWB];
  __shared__ __align__(8) unsigned long long mbar;
  __shared__ uint32_t tmem_base;
  const int tid = threadIdx.x, warp = tid >> 5, lane = tid & 31;
  uint32_t rank = 0;
  if constexpr (G == 2) asm volatile("mov.u32 %0, %%cluster_ctarank;" : "=r"(rank));
  const uint32_t lbo = variant == 0 ? 128u : 256u, sbo = variant == 0 ? 256u : 128u;
  // K-major, no swizzle: 16-byte row granule (r, h) at (r/8)*256 + h*128 + (r%8)*16, T007's placement.
  for (int j = 0; j < NMMA; ++j) {
    for (int i = tid; i < M * 2; i += 128) {
      const int r = i >> 1, h = i & 1;
      *(uint4*)(sA[j] + (r / 8) * 256 + h * 128 + (r % 8) * 16) = *(const uint4*)(A + ((size_t)j * M + r) * ROWB + h * 16);
    }
    for (int i = tid; i < N * 2; i += 128) {
      const int r = i >> 1, h = i & 1;
      *(uint4*)(sB[j] + (r / 8) * 256 + h * 128 + (r % 8) * 16) = *(const uint4*)(B + ((size_t)j * N + r) * ROWB + h * 16);
    }
  }
  if (tid == 0) asm volatile("mbarrier.init.shared::cta.b64 [%0], 1;" :: "r"(smem_u32(&mbar)) : "memory");
  asm volatile("fence.proxy.async.shared::cta;" ::: "memory");
  asm volatile("fence.mbarrier_init.release.cluster;" ::: "memory");
  __syncthreads();
  if (warp == 0) {
    if constexpr (G == 1) {
      asm volatile("tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [%0], 32;" :: "r"(smem_u32(&tmem_base)) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;" ::: "memory");
    } else {
      asm volatile("tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [%0], 32;" :: "r"(smem_u32(&tmem_base)) : "memory");
      asm volatile("tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;" ::: "memory");
    }
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  __syncthreads();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  const uint32_t tbase = tmem_base;
  const uint32_t taddr = tbase + ((uint32_t)(warp * 32) << 16);
  {
    uint32_t v[16];
    for (int j = 0; j < 16; ++j) v[j] = __float_as_uint(C[(warp * 32 + lane) * N + j]);
    asm volatile("tcgen05.st.sync.aligned.32x32b.x16.b32 [%0], {%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15,%16};"
                 :: "r"(taddr), "r"(v[0]), "r"(v[1]), "r"(v[2]), "r"(v[3]), "r"(v[4]), "r"(v[5]), "r"(v[6]), "r"(v[7]),
                    "r"(v[8]), "r"(v[9]), "r"(v[10]), "r"(v[11]), "r"(v[12]), "r"(v[13]), "r"(v[14]), "r"(v[15]) : "memory");
    asm volatile("tcgen05.wait::st.sync.aligned;" ::: "memory");
  }
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  if constexpr (G == 1) __syncthreads();
  else asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (tid == 0 && rank == 0) {
    // D f32 (bits 4-5 = 1); A, B f16 or e4m3 (type code 0 for both kinds); K-major; N>>3 at 17; M>>4 at 24.
    const uint32_t idesc = (1u << 4) | ((uint32_t)(N >> 3) << 17) | ((uint32_t)((G == 1 ? M : 2 * M) >> 4) << 24);
    for (int j = 0; j < NMMA; ++j)
      mma<G, KIND>(tbase, make_desc(smem_u32(sA[j]), lbo, sbo), make_desc(smem_u32(sB[j]), lbo, sbo), idesc);
    if constexpr (G == 1)
      asm volatile("tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [%0];"
                   :: "r"(smem_u32(&mbar)) : "memory");
    else
      asm volatile("tcgen05.commit.cta_group::2.mbarrier::arrive::one.shared::cluster.multicast::cluster.b64 [%0], %1;"
                   :: "r"(smem_u32(&mbar)), "h"((unsigned short)3) : "memory");
  }
  __syncwarp();
  uint32_t done = 0;
  unsigned long long t_start; asm volatile("mov.u64 %0,%%globaltimer;" : "=l"(t_start));
  while (!done) {   // bounded by time: 100 ms
    asm volatile("{\n\t.reg .pred P;\n\tmbarrier.try_wait.parity.shared::cta.b64 P, [%1], %2;\n\tselp.u32 %0, 1, 0, P;\n\t}"
                 : "=r"(done) : "r"(smem_u32(&mbar)), "r"(0u) : "memory");
    unsigned long long t_now; asm volatile("mov.u64 %0,%%globaltimer;" : "=l"(t_now));
    if (!done && t_now - t_start > 100000000ull) { atomicExch(&g_timeout, 1u); break; }
  }
  __syncwarp();
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  uint32_t r[16];
  asm volatile("tcgen05.ld.sync.aligned.32x32b.x16.b32 {%0,%1,%2,%3,%4,%5,%6,%7,%8,%9,%10,%11,%12,%13,%14,%15}, [%16];\n\t"
               "tcgen05.wait::ld.sync.aligned;"
               : "=r"(r[0]), "=r"(r[1]), "=r"(r[2]), "=r"(r[3]), "=r"(r[4]), "=r"(r[5]), "=r"(r[6]), "=r"(r[7]),
                 "=r"(r[8]), "=r"(r[9]), "=r"(r[10]), "=r"(r[11]), "=r"(r[12]), "=r"(r[13]), "=r"(r[14]), "=r"(r[15])
               : "r"(taddr) : "memory");
  for (int j = 0; j < 16; ++j) D[((size_t)rank * M + warp * 32 + lane) * N + j] = __uint_as_float(r[j]);
  asm volatile("tcgen05.fence::before_thread_sync;" ::: "memory");
  if constexpr (G == 1) __syncthreads();
  else asm volatile("barrier.cluster.arrive.release.aligned;\n\tbarrier.cluster.wait.acquire.aligned;" ::: "memory");
  asm volatile("tcgen05.fence::after_thread_sync;" ::: "memory");
  if (warp == 0) {
    if constexpr (G == 1) asm volatile("tcgen05.dealloc.cta_group::1.sync.aligned.b32 %0, 32;" :: "r"(tbase) : "memory");
    else asm volatile("tcgen05.dealloc.cta_group::2.sync.aligned.b32 %0, 32;" :: "r"(tbase) : "memory");
  }
  if (tid == 0) info[rank] = tbase;
}

// ---------------- host: formats and MMA-Sim ----------------
struct Fmt { int eb, mb; };
static const Fmt FH = {5, 10}, FE4M3 = {4, 3};
static double dec(uint32_t bits, Fmt f, bool e4m3) {
  const int B = (1 << (f.eb - 1)) - 1;
  const uint32_t s = (bits >> (f.eb + f.mb)) & 1u, ef = (bits >> f.mb) & ((1u << f.eb) - 1u), mf = bits & ((1u << f.mb) - 1u);
  double v;
  if (!e4m3 && ef == (1u << f.eb) - 1u) v = mf ? NAN : INFINITY;
  else if (e4m3 && ef == 15u && mf == 7u) v = NAN;
  else if (ef == 0) v = ldexp((double)mf, 1 - B - f.mb);
  else v = ldexp((double)(mf | (1u << f.mb)), (int)ef - B - f.mb);
  return s ? -v : v;
}
static uint32_t enc(double v, int kind) {  // exact f16 (kind 0) or e4m3 (kind 1) encoding, else abort
  const Fmt f = kind == 0 ? FH : FE4M3;
  const int B = (1 << (f.eb - 1)) - 1;
  const double a = fabs(v);
  uint32_t bits = (std::signbit(v) ? 1u : 0u) << (f.eb + f.mb);
  if (a != 0) {
    int e; frexp(a, &e);
    const int E = e - 1;
    if (E < 1 - B) bits |= (uint32_t)(a / ldexp(1.0, 1 - B - f.mb));
    else bits |= ((uint32_t)(E + B) << f.mb) | ((uint32_t)(a / ldexp(1.0, E - f.mb)) - (1u << f.mb));
  }
  if (dec(bits, f, kind == 1) != v) { printf("internal: %.17g not representable\n", v); exit(1); }
  return bits;
}
static double rz32(double v) {
  if (v == 0) return 0.0;
  int e; frexp(fabs(v), &e);
  const double q = ldexp(1.0, std::max(e - 1, -126) - 23), r = trunc(fabs(v) / q) * q;
  return copysign(r < ldexp(1.0, 128) ? r : INFINITY, v);
}
// MMA-Sim's tcgen05 / mma.sync Blackwell block (github.com/microsoft/MMA-Sim at 44b3ac0, t_fdpa): products exact,
// subnormal inputs at their format's minimum normal exponent, zero terms at -133, every term (C included)
// truncated to F bits below the largest exponent, summed exactly; the block result converted by `conv`.
struct Term { double s; int e; };
static Term raw(double v, int esub) {
  if (v == 0) return {0.0, INT_MIN};
  int e; double m = frexp(fabs(v), &e); m *= 2; e -= 1;
  if (e < esub) { m = ldexp(m, e - esub); e = esub; }
  return {std::signbit(v) ? -m : m, e};
}
static double block(const std::vector<double>& a, const std::vector<double>& b, double c, int esub, int F, bool rn) {
  std::vector<Term> t;
  for (size_t k = 0; k < a.size(); k++) {
    const Term p = raw(a[k], esub), q = raw(b[k], esub);
    if (p.s == 0 || q.s == 0) t.push_back({0.0, -133}); else t.push_back({p.s * q.s, p.e + q.e});
  }
  const Term z = raw(c, -126);
  t.push_back(z.s == 0 ? Term{0.0, -133} : z);
  int em = INT_MIN;
  for (const Term& x : t) em = std::max(em, x.e);
  double sum = 0;
  for (const Term& x : t) sum += trunc(ldexp(x.s, x.e - em + F));
  const double v = ldexp(sum, em - F);
  return rn ? (double)(float)v : rz32(v);
}

#define CK(x) do { cudaError_t err_ = (x); if (err_ != cudaSuccess) { \
  printf("CUDA error %s at line %d\n", cudaGetErrorString(err_), __LINE__); exit(1); } } while (0)

struct Case { int G, KIND, NMMA; };
// a[j][m][k], b[j][k] (only column n=0 of B is used by the probes; the self-check fills every column).
struct Data { std::vector<double> a, b, c; };  // a: NMMA*M*K, b: NMMA*N*K (row n = column n), c: M*N

static int Kof(int kind) { return kind == 0 ? 16 : 32; }

template <int G, int KIND, int NMMA>
static void launch(const uint8_t* dA, const uint8_t* dB, const float* dC, float* dD, uint32_t* dI, int variant) {
  if (G == 1) {
    probe<G, KIND, NMMA><<<1, 128>>>(dA, dB, dC, dD, dI, variant);
  } else {
    cudaLaunchConfig_t cfg;
    memset(&cfg, 0, sizeof(cfg));
    cfg.gridDim = dim3(2); cfg.blockDim = dim3(128);
    cudaLaunchAttribute at[1];
    at[0].id = cudaLaunchAttributeClusterDimension;
    at[0].val.clusterDim.x = 2; at[0].val.clusterDim.y = 1; at[0].val.clusterDim.z = 1;
    cfg.attrs = at; cfg.numAttrs = 1;
    CK(cudaLaunchKernelEx(&cfg, probe<G, KIND, NMMA>, dA, dB, dC, dD, dI, variant));
  }
}

// Runs one configuration; returns D for every CTA (G*M rows x N).
static std::vector<float> run(const Case& cs, const Data& d, int variant) {
  const int K = Kof(cs.KIND);
  std::vector<uint8_t> A((size_t)cs.NMMA * M * ROWB, 0), B((size_t)cs.NMMA * N * ROWB, 0);
  for (int j = 0; j < cs.NMMA; ++j) {
    for (int m = 0; m < M; ++m) for (int k = 0; k < K; ++k) {
      const uint32_t e = enc(d.a[((size_t)j * M + m) * K + k], cs.KIND);
      uint8_t* p = &A[((size_t)j * M + m) * ROWB];
      if (cs.KIND == 0) { p[2 * k] = e & 0xff; p[2 * k + 1] = e >> 8; } else p[k] = (uint8_t)e;
    }
    for (int n = 0; n < N; ++n) for (int k = 0; k < K; ++k) {
      const uint32_t e = enc(d.b[((size_t)j * N + n) * K + k], cs.KIND);
      uint8_t* p = &B[((size_t)j * N + n) * ROWB];
      if (cs.KIND == 0) { p[2 * k] = e & 0xff; p[2 * k + 1] = e >> 8; } else p[k] = (uint8_t)e;
    }
  }
  std::vector<float> C(M * N);
  for (int i = 0; i < M * N; ++i) C[i] = (float)d.c[i];
  uint8_t *dA, *dB; float *dC, *dD; uint32_t* dI;
  CK(cudaMalloc(&dA, A.size())); CK(cudaMalloc(&dB, B.size()));
  CK(cudaMalloc(&dC, M * N * 4)); CK(cudaMalloc(&dD, (size_t)cs.G * M * N * 4)); CK(cudaMalloc(&dI, 8));
  CK(cudaMemcpy(dA, A.data(), A.size(), cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dB, B.data(), B.size(), cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dC, C.data(), M * N * 4, cudaMemcpyHostToDevice));
  CK(cudaMemset(dD, 0xff, (size_t)cs.G * M * N * 4)); CK(cudaMemset(dI, 0, 8));
  if (cs.G == 1 && cs.KIND == 0 && cs.NMMA == 1) launch<1, 0, 1>(dA, dB, dC, dD, dI, variant);
  else if (cs.G == 1 && cs.KIND == 1 && cs.NMMA == 1) launch<1, 1, 1>(dA, dB, dC, dD, dI, variant);
  else if (cs.G == 1 && cs.KIND == 0 && cs.NMMA == 2) launch<1, 0, 2>(dA, dB, dC, dD, dI, variant);
  else launch<2, 0, 1>(dA, dB, dC, dD, dI, variant);
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  unsigned to = 0;
  CK(cudaMemcpyFromSymbol(&to, g_timeout, sizeof(unsigned)));
  if (to) { printf("VERDICT TIMEOUT (commit arrival never observed; no numeric conclusion)\n"); exit(0); }
  std::vector<float> out((size_t)cs.G * M * N);
  uint32_t info[2];
  CK(cudaMemcpy(out.data(), dD, out.size() * 4, cudaMemcpyDeviceToHost));
  CK(cudaMemcpy(info, dI, 8, cudaMemcpyDeviceToHost));
  if (cs.G == 2) printf("  pair Tensor Memory bases: rank0 0x%08x rank1 0x%08x\n", info[0], info[1]);
  cudaFree(dA); cudaFree(dB); cudaFree(dC); cudaFree(dD); cudaFree(dI);
  return out;
}

// Small integers: exact under every datapath. B rows 8..15 repeat rows 0..7, so the check holds whether a pair
// splits B by columns between its CTAs or takes all of it from one CTA.
static Data selfcheck_data(const Case& cs) {
  const int K = Kof(cs.KIND);
  Data d{std::vector<double>((size_t)cs.NMMA * M * K), std::vector<double>((size_t)cs.NMMA * N * K), std::vector<double>(M * N)};
  for (int j = 0; j < cs.NMMA; ++j) {
    for (int m = 0; m < M; ++m) for (int k = 0; k < K; ++k) d.a[((size_t)j * M + m) * K + k] = ((m + 3 * k + j) % 5) - 2;
    for (int n = 0; n < N; ++n) for (int k = 0; k < K; ++k) d.b[((size_t)j * N + n) * K + k] = ((3 * (n % 8) + k + j) % 5) - 2;
  }
  for (int i = 0; i < M * N; ++i) d.c[i] = (i % 3);
  return d;
}
static int selfcheck(const Case& cs, const char* name) {
  const Data d = selfcheck_data(cs);
  const int K = Kof(cs.KIND);
  for (int v = 0; v < 2; ++v) {
    const std::vector<float> out = run(cs, d, v);
    int bad = 0;
    for (int r = 0; r < cs.G * M; ++r) for (int n = 0; n < N; ++n) {
      const int m = r % M;
      double s = d.c[m * N + n];
      for (int j = 0; j < cs.NMMA; ++j) for (int k = 0; k < K; ++k)
        s += d.a[((size_t)j * M + m) * K + k] * d.b[((size_t)j * N + n) * K + k];
      bad += out[(size_t)r * N + n] != (float)s;
    }
    printf("  selfcheck %s variant=%d mismatches=%d\n", name, v, bad);
    if (bad == 0) return v;
  }
  return -1;
}

// Probe rows: B columns 0 and 8 (identical, so a pair may split B by columns or not) carry the probe; every other
// column is zero. Even K slots of those columns hold `big`, odd slots `small`. Rows with m%64 < 32, "cancel":
//   C = s*2^E, product -s*2^E at an even slot, s*1.5*2^(E-e) at an odd slot, e = ebase + (m%64)/4. With two MMAs,
//   odd rows (type Y) put the small product in MMA 0 and the cancelling one in MMA 1, even rows (type X) the reverse.
// Rows with m%64 >= 32, "conversion": C = s*2^E, product s*1.75*2^(E-24) at an odd slot (C alone where e4m3
//   cannot hold that operand). s = +1 for m < 64, -1 above.
struct RowSpec { int e; double s; bool cancel; int type; };

int main(int argc, char** argv) {
  const bool part_c_only = argc == 2 && std::strcmp(argv[1], "--part-c") == 0;
  if (argc != 1 && !part_c_only) return 2;
  setvbuf(stdout, nullptr, _IOLBF, 0);
  cudaDeviceProp prop;
  CK(cudaGetDeviceProperties(&prop, 0));
  printf("tcgen05-group2-f8-chain on %s (cc %d.%d)\n", prop.name, prop.major, prop.minor);
  int verdicts_ok = 1;

  // ---- part A and B and C share this row builder ----
  auto build = [&](const Case& cs, int E, int ebase, double big, double small, std::vector<RowSpec>& spec) {
    const int K = Kof(cs.KIND);
    Data d{std::vector<double>((size_t)cs.NMMA * M * K, 0.0), std::vector<double>((size_t)cs.NMMA * N * K, 0.0),
           std::vector<double>(M * N, 0.0)};
    for (int j = 0; j < cs.NMMA; ++j)
      for (int k = 0; k < K; ++k)
        d.b[((size_t)j * N + 0) * K + k] = d.b[((size_t)j * N + 8) * K + k] = (k % 2 == 0) ? big : small;
    spec.assign(M, RowSpec{0, 0, false, 0});
    for (int m = 0; m < M; ++m) {
      const double s = m < 64 ? 1.0 : -1.0;
      const int k0 = 2 * (m % 8) % K, k1 = (2 * ((m / 8) % 8) + 1) % K;
      d.c[m * N] = d.c[m * N + 8] = s * ldexp(1.0, E);
      if ((m % 64) < 32) {
        const int e = ebase + (m % 64) / 4;
        const int type = cs.NMMA == 2 ? (m % 2) : 0;
        const int jc = type == 0 ? 0 : 1, jt = cs.NMMA == 2 ? 1 - jc : 0;
        d.a[((size_t)jc * M + m) * K + k0] = -s * ldexp(1.0, E) / big;
        d.a[((size_t)jt * M + m) * K + k1] = s * 1.5 * ldexp(1.0, E - e) / small;
        spec[m] = RowSpec{e, s, true, type};
      } else {
        if (!(cs.KIND == 1 && E < 16)) d.a[(size_t)m * K + k1] = s * 1.75 * ldexp(1.0, E - 24) / small;
        spec[m] = RowSpec{24, s, false, 0};
      }
    }
    return d;
  };
  // MMA-Sim prediction for one row: each MMA instruction is one block (K <= 32 for these kinds), F = 25, RZ to f32.
  auto predict = [&](const Case& cs, const Data& d, int m, int F, bool rn, bool fused) {
    const int K = Kof(cs.KIND), esub = cs.KIND == 0 ? -14 : -6;
    double c = d.c[m * N];
    if (fused) {
      std::vector<double> a, b;
      for (int j = 0; j < cs.NMMA; ++j) for (int k = 0; k < K; ++k) {
        a.push_back(d.a[((size_t)j * M + m) * K + k]); b.push_back(d.b[((size_t)j * N) * K + k]);
      }
      return block(a, b, c, esub, F, rn);
    }
    for (int j = 0; j < cs.NMMA; ++j) {
      std::vector<double> a(K), b(K);
      for (int k = 0; k < K; ++k) { a[k] = d.a[((size_t)j * M + m) * K + k]; b[k] = d.b[((size_t)j * N) * K + k]; }
      c = block(a, b, c, esub, F, rn);
    }
    return c;
  };
  // Compares D (all CTAs) with a predictor; returns the number of rows that differ (column 0 and zero columns).
  auto score = [&](const Case& cs, const Data& d, const std::vector<float>& out, int F, bool rn, bool fused, bool show) {
    int bad = 0, shown = 0;
    for (int r = 0; r < cs.G * M; ++r) {
      const int m = r % M;
      const double p = predict(cs, d, m, F, rn, fused);
      bool ok = true;
      for (int n = 0; n < N; ++n) ok = ok && out[(size_t)r * N + n] == ((n % 8) == 0 ? (float)p : 0.f);
      if (!ok) { ++bad; if (show && shown++ < 12) printf("    row %3d (cta %d): D=%a predicted %a\n", m, r / M, out[(size_t)r * N], p); }
    }
    return bad;
  };

  // ---------- part B: kind::f8f6f4, e4m3, cta_group::1 ----------
  if (!part_c_only) {
    const Case cs{1, 1, 1};
    printf("part B: tcgen05.mma.cta_group::1.kind::f8f6f4, e4m3 A/B, f32 D, M=128 N=16 K=32\n");
    const int v = selfcheck(cs, "f8f6f4");
    if (v < 0) { printf("VERDICT_B SETUP_FAILED\n"); verdicts_ok = 0; }
    else {
      // Two sweeps: E=8 with e = 13..20, and E=16 with e = 21..28 (B column 0: 256 in even slots, 2^-6 in odd).
      const int Es[2] = {8, 16}, eb[2] = {13, 21};
      bool fit[2][41], fitRN[2][41];
      for (int sw = 0; sw < 2; ++sw) {
        std::vector<RowSpec> spec;
        const Data d = build(cs, Es[sw], eb[sw], 256.0, ldexp(1.0, -6), spec);
        const std::vector<float> out = run(cs, d, v);
        for (int m = 0; m < 32; m += 4)
          printf("  E=%2d e=%2d D=%-14a (exact %a)\n", Es[sw], spec[m].e, out[(size_t)m * N], ldexp(1.5, Es[sw] - spec[m].e));
        printf("  sweep E=%d (e=%d..%d) fits aligned truncation with F in {", Es[sw], eb[sw], eb[sw] + 7);
        for (int F = 10; F <= 40; ++F) {
          fit[sw][F] = score(cs, d, out, F, false, false, false) == 0;
          fitRN[sw][F] = score(cs, d, out, F, true, false, false) == 0;
          if (fit[sw][F]) printf(" %d", F);
        }
        printf(" } (RZ to f32)%s\n", [&] { for (int F = 10; F <= 40; ++F) if (fitRN[sw][F] && !fit[sw][F]) return "; some F fit only with RN conversion"; return ""; }());
        bool any = false;
        for (int F = 10; F <= 40; ++F) any = any || fit[sw][F] || fitRN[sw][F];
        if (!any) score(cs, d, out, 25, false, false, true);
      }
      int Fboth = -1;
      for (int F = 10; F <= 40; ++F) if (fit[0][F] && fit[1][F] && Fboth < 0) Fboth = F;
      if (fit[0][25] && fit[1][25] && !fit[1][24] && !fit[1][26]) printf("VERDICT_B E4M3_ALIGNED_TRUNCATION_F25 (MMA-Sim)\n");
      else if (Fboth > 0) printf("VERDICT_B E4M3_ALIGNED_TRUNCATION (F fitting both sweeps starts at %d; see sweeps)\n", Fboth);
      else printf("VERDICT_B E4M3_OTHER (see rows)\n");
    }
  }

  // ---------- part C: two chained kind::f16 MMAs, cta_group::1 ----------
  {
    const Case cs{1, 0, 2};
    printf("part C: two back-to-back tcgen05.mma.cta_group::1.kind::f16 into one accumulator, M=128 N=16 K=16+16\n");
    const int v = selfcheck(cs, "chain");
    if (v < 0) { printf("VERDICT_C SETUP_FAILED\n"); verdicts_ok = 0; }
    else {
      std::vector<RowSpec> spec;
      const Data d = build(cs, 0, 21, 1.0, ldexp(1.0, -14), spec);
      const std::vector<float> out = run(cs, d, v);
      for (int m = 0; m < 32; ++m)
        if (m % 4 < 2)
          printf("  type %c e=%2d D=%-14a (exact %a)\n", spec[m].type ? 'Y' : 'X', spec[m].e, out[(size_t)m * N], ldexp(1.5, -spec[m].e));
      const int perRZ = score(cs, d, out, 25, false, false, true);
      const int perRN = score(cs, d, out, 25, true, false, false);
      const int fused = score(cs, d, out, 25, false, true, false);
      printf("  rows differing: per-instruction RZ (MMA-Sim) %d, per-instruction RN %d, one fused window %d (of %d)\n",
             perRZ, perRN, fused, M);
      printf("VERDICT_C %s\n", perRZ == 0 ? "PER_INSTRUCTION_TRUNCATION (MMA-Sim)" : perRN == 0 ? "PER_INSTRUCTION_ROUND_NEAREST" :
             fused == 0 ? "FUSED_ACROSS_INSTRUCTIONS" : "OTHER (see rows)");
    }
  }

  // ---------- part A: kind::f16, cta_group::2 against cta_group::1 ----------
  if (!part_c_only) {
    printf("part A: tcgen05.mma.kind::f16, cta_group::1 (M=128) and cta_group::2 (M=256 over a cluster pair), N=16 K=16\n");
    const Case c1{1, 0, 1}, c2{2, 0, 1};
    const int v1 = selfcheck(c1, "group1"), v2 = selfcheck(c2, "group2");
    if (v1 < 0 || v2 < 0) { printf("VERDICT_A SETUP_FAILED (group1 variant %d, group2 variant %d)\n", v1, v2); verdicts_ok = 0; }
    else {
      std::vector<RowSpec> spec;
      const Data d = build(c1, 0, 21, 1.0, ldexp(1.0, -14), spec);  // T007's rows
      const std::vector<float> o1 = run(c1, d, v1), o2 = run(c2, d, v2);
      int same = 0;
      for (int r = 0; r < 2 * M; ++r) {
        bool eq = true;
        for (int n = 0; n < N; ++n) eq = eq && (o2[(size_t)r * N + n] == o1[(size_t)(r % M) * N + n]);
        same += eq;
      }
      const int g1 = score(c1, d, o1, 25, false, false, true), g2 = score(c2, d, o2, 25, false, false, true);
      printf("  group1 rows differing from MMA-Sim: %d of %d; group2: %d of %d; group2 rows equal to group1: %d of %d\n",
             g1, M, g2, 2 * M, same, 2 * M);
      printf("VERDICT_A %s\n", same == 2 * M ? (g2 == 0 ? "GROUP2_EQUALS_GROUP1 (both MMA-Sim)" : "GROUP2_EQUALS_GROUP1 (not MMA-Sim)")
                                              : "GROUP2_DIFFERS_FROM_GROUP1");
    }
  }
  (void)verdicts_ok;
  return 0;
}
