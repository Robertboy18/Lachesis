// mma-sync-edges: mma.sync results outside what B300 R2 measured. Covers f16 accumulators (final rounding, the
// window before it, overflow, subnormal output); subnormal f16/bf16/tf32 inputs (flushed or kept, and which exponent
// sets the alignment window); how a tf32 operand reads the low 13 bits of its b32 register, and what cvt.rna.tf32.f32
// produces (ledger L041, L215, L250). f32 overflow before cancellation (L227) is test T017's. Each probe sets D[0][0].
// Build: nvcc -O3 -arch=sm_103a test.cu -o mma-sync-edges      Run: ./mma-sync-edges
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <climits>
#include <vector>
#include <algorithm>
#include <cuda_runtime.h>

enum Kind { F16F32 = 0, BF16F32 = 1, TF32F32 = 2, F16F16 = 3 };
static const char* kname[4] = {"f32.f16", "f32.bf16", "f32.tf32", "f16.f16"};
static int Kof(int kind) { return kind == TF32F32 ? 8 : 16; }

// A: 16 x K element bit patterns, row-major. B: K x 8, B[k*8+n]. C, D: 16 x 8 bit patterns (f32, or f16 in the low
// 16 bits). Fragment layouts: PTX "Matrix Fragments for mma.m16n8k16 with floating point type" and m16n8k8 (tf32),
// as in B300 R2's harness.
__global__ void mma_k(int kind, const uint32_t* A, const uint32_t* B, const uint32_t* C, uint32_t* D) {
  const int lane = threadIdx.x, g = lane >> 2, t = lane & 3;
  uint32_t d[4] = {0u, 0u, 0u, 0u};
  const uint32_t ci[4] = {C[g * 8 + 2 * t], C[g * 8 + 2 * t + 1], C[(g + 8) * 8 + 2 * t], C[(g + 8) * 8 + 2 * t + 1]};
  if (kind == TF32F32) {
    const int K = 8;
    const uint32_t a[4] = {A[g * K + t], A[(g + 8) * K + t], A[g * K + t + 4], A[(g + 8) * K + t + 4]};
    const uint32_t b[2] = {B[t * 8 + g], B[(t + 4) * 8 + g]};
    float f[4];
    asm volatile("mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32 {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};"
                 : "=f"(f[0]), "=f"(f[1]), "=f"(f[2]), "=f"(f[3])
                 : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]),
                   "f"(__uint_as_float(ci[0])), "f"(__uint_as_float(ci[1])), "f"(__uint_as_float(ci[2])), "f"(__uint_as_float(ci[3])));
    for (int i = 0; i < 4; i++) d[i] = __float_as_uint(f[i]);
  } else {
    const int K = 16;
    auto P = [](uint32_t lo, uint32_t hi) -> uint32_t { return (lo & 0xffffu) | (hi << 16); };
    const uint32_t a[4] = {P(A[g * K + 2 * t], A[g * K + 2 * t + 1]), P(A[(g + 8) * K + 2 * t], A[(g + 8) * K + 2 * t + 1]),
                           P(A[g * K + 2 * t + 8], A[g * K + 2 * t + 9]), P(A[(g + 8) * K + 2 * t + 8], A[(g + 8) * K + 2 * t + 9])};
    const uint32_t b[2] = {P(B[(2 * t) * 8 + g], B[(2 * t + 1) * 8 + g]), P(B[(2 * t + 8) * 8 + g], B[(2 * t + 9) * 8 + g])};
    if (kind == F16F16) {
      const uint32_t c[2] = {P(ci[0], ci[1]), P(ci[2], ci[3])};
      uint32_t h[2];
      asm volatile("mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16 {%0,%1}, {%2,%3,%4,%5}, {%6,%7}, {%8,%9};"
                   : "=r"(h[0]), "=r"(h[1])
                   : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]), "r"(c[0]), "r"(c[1]));
      d[0] = h[0] & 0xffffu; d[1] = h[0] >> 16; d[2] = h[1] & 0xffffu; d[3] = h[1] >> 16;
    } else {
      float f[4];
      if (kind == F16F32)
        asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};"
                     : "=f"(f[0]), "=f"(f[1]), "=f"(f[2]), "=f"(f[3])
                     : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]),
                       "f"(__uint_as_float(ci[0])), "f"(__uint_as_float(ci[1])), "f"(__uint_as_float(ci[2])), "f"(__uint_as_float(ci[3])));
      else
        asm volatile("mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32 {%0,%1,%2,%3}, {%4,%5,%6,%7}, {%8,%9}, {%10,%11,%12,%13};"
                     : "=f"(f[0]), "=f"(f[1]), "=f"(f[2]), "=f"(f[3])
                     : "r"(a[0]), "r"(a[1]), "r"(a[2]), "r"(a[3]), "r"(b[0]), "r"(b[1]),
                       "f"(__uint_as_float(ci[0])), "f"(__uint_as_float(ci[1])), "f"(__uint_as_float(ci[2])), "f"(__uint_as_float(ci[3])));
      for (int i = 0; i < 4; i++) d[i] = __float_as_uint(f[i]);
    }
  }
  D[g * 8 + 2 * t] = d[0]; D[g * 8 + 2 * t + 1] = d[1]; D[(g + 8) * 8 + 2 * t] = d[2]; D[(g + 8) * 8 + 2 * t + 1] = d[3];
}

__global__ void cvt_tf32_k(const uint32_t* in, uint32_t* out, int n) {
  const int i = threadIdx.x;
  if (i >= n) return;
  uint32_t r;
  asm volatile("cvt.rna.tf32.f32 %0, %1;" : "=r"(r) : "f"(__uint_as_float(in[i])));
  out[i] = r;
}

// ---------------- host: exact codecs ----------------
struct Fmt { int eb, mb; };
static const Fmt FH = {5, 10}, FB = {8, 7}, FS = {8, 23};
static double dec(uint32_t bits, Fmt f) {
  const int B = (1 << (f.eb - 1)) - 1;
  const uint32_t s = (bits >> (f.eb + f.mb)) & 1u, ef = (bits >> f.mb) & ((1u << f.eb) - 1u), mf = bits & ((1u << f.mb) - 1u);
  double v;
  if (ef == (1u << f.eb) - 1u) v = mf ? NAN : INFINITY;
  else if (ef == 0) v = ldexp((double)mf, 1 - B - f.mb);
  else v = ldexp((double)(mf | (1u << f.mb)), (int)ef - B - f.mb);
  return s ? -v : v;
}
static uint32_t enc(double v, Fmt f) {  // exact encoding of a representable finite value, else abort
  const int B = (1 << (f.eb - 1)) - 1;
  const uint32_t s = std::signbit(v) ? 1u : 0u;
  const double a = fabs(v);
  uint32_t bits = s << (f.eb + f.mb);
  if (a != 0) {
    int e; frexp(a, &e);
    const int E = e - 1;
    if (E < 1 - B) bits |= (uint32_t)(a / ldexp(1.0, 1 - B - f.mb));
    else bits |= ((uint32_t)(E + B) << f.mb) | ((uint32_t)(a / ldexp(1.0, E - f.mb)) - (1u << f.mb));
  }
  if (dec(bits, f) != v) { printf("internal: %.17g is not representable\n", v); exit(1); }
  return bits;
}
static Fmt infmt(int kind) { return kind == BF16F32 ? FB : kind == TF32F32 ? FS : FH; }
static Fmt outfmt(int kind) { return kind == F16F16 ? FH : FS; }
static double tf32_trunc(double v) { return dec(enc(v, FS) & 0xffffe000u, FS); }

// ---------------- host: predictors ----------------
// Truncation to f32. On overflow MMA-Sim's code yields infinity (its final double-to-float conversion); IEEE
// round-toward-zero yields the largest finite value instead (sat = true).
static double rz32(double v, bool sat) {
  if (v == 0 || std::isnan(v) || std::isinf(v)) return v == 0 ? 0.0 : v;
  int e; frexp(fabs(v), &e);
  const double q = ldexp(1.0, std::max(e - 1, -126) - 23), r = trunc(fabs(v) / q) * q;
  return copysign(r < ldexp(1.0, 128) ? r : sat ? ldexp(2.0 - ldexp(1.0, -23), 127) : INFINITY, v);
}
static double rn32(double v) { return (double)(float)v; }
static double rne16(double v) {
  if (v == 0 || std::isnan(v) || std::isinf(v)) return v == 0 ? 0.0 : v;
  int e; frexp(fabs(v), &e);
  const double q = ldexp(1.0, std::max(e - 1, -14) - 10), r = nearbyint(fabs(v) / q) * q;
  return copysign(r > 65504.0 ? INFINITY : r, v);
}
static double rz16(double v) {
  if (v == 0 || std::isnan(v) || std::isinf(v)) return v == 0 ? 0.0 : v;
  int e; frexp(fabs(v), &e);
  const double q = ldexp(1.0, std::max(e - 1, -14) - 10), r = trunc(fabs(v) / q) * q;
  return copysign(r > 65504.0 ? 65504.0 : r, v);
}
// MMA-Sim's Blackwell mma.sync (github.com/microsoft/MMA-Sim at 44b3ac0, nv_ptx/sim.py and arithmetic/fdpa.py t_fdpa):
// a subnormal input keeps its unnormalized significand with its format's minimum normal exponent; a product's
// exponent is the sum of its inputs' exponents; zero terms get e_zero (-133 for f32 D, -21 for f16 D); every term,
// C included, is truncated toward zero to F = 25 bits below the largest exponent, summed exactly, then converted
// RZ to f32 or RNE to f16. tf32 inputs are first truncated to 10 mantissa bits. K <= 16 is one block here.
struct Term { double s; int e; };
static Term raw(double v, int esub) {
  if (v == 0) return {0.0, INT_MIN};
  int e; double m = frexp(fabs(v), &e); m *= 2; e -= 1;
  if (e < esub) { m = ldexp(m, e - esub); e = esub; }
  return {std::signbit(v) ? -m : m, e};
}
static double mmasim(int kind, const std::vector<double>& a, const std::vector<double>& b, double c) {
  const bool h = kind == F16F16;
  const int F = 25, ez = h ? -21 : -133, esub = kind == F16F32 || kind == F16F16 ? -14 : -126;
  std::vector<Term> t;
  for (size_t k = 0; k < a.size(); k++) {
    const double x = kind == TF32F32 ? tf32_trunc(a[k]) : a[k], y = kind == TF32F32 ? tf32_trunc(b[k]) : b[k];
    const Term p = raw(x, esub), q = raw(y, esub);
    if (p.s == 0 || q.s == 0) t.push_back({0.0, ez}); else t.push_back({p.s * q.s, p.e + q.e});
  }
  const Term z = raw(c, h ? -14 : -126);
  t.push_back(z.s == 0 ? Term{0.0, ez} : z);
  int em = INT_MIN;
  for (const Term& x : t) em = std::max(em, x.e);
  double sum = 0;
  for (const Term& x : t) sum += trunc(ldexp(x.s, x.e - em + F));
  const double v = ldexp(sum, em - F);
  return h ? rne16(v) : rz32(v, false);
}
// Alternatives: exact sum rounded once to D (nearest, toward zero); IEEE accumulation in K order, C first, each step
// rounded to nearest in D's format. Products are exact in double for every probe here. tf32 operands are taken at
// full f32 value for these (a datapath that rounds or truncates them shows up as a mismatch with all three).
static long double exact_sum(const std::vector<double>& a, const std::vector<double>& b, double c) {
  long double s = 0;
  for (size_t k = 0; k < a.size(); k++) s += (long double)a[k] * b[k];
  return s + c;
}
static double seq_rn(int kind, const std::vector<double>& a, const std::vector<double>& b, double c) {
  double acc = c;
  for (size_t k = 0; k < a.size(); k++) acc = kind == F16F16 ? rne16(acc + a[k] * b[k]) : rn32(acc + a[k] * b[k]);
  return acc;
}

#define CK(x) do { cudaError_t err_ = (x); if (err_ != cudaSuccess) { \
  printf("CUDA error %s at line %d\n", cudaGetErrorString(err_), __LINE__); exit(1); } } while (0)

static std::vector<uint32_t> run(int kind, const std::vector<uint32_t>& A, const std::vector<uint32_t>& B,
                                 const std::vector<uint32_t>& C) {
  const int K = Kof(kind);
  uint32_t *dA, *dB, *dC, *dD;
  CK(cudaMalloc(&dA, 16 * K * 4)); CK(cudaMalloc(&dB, K * 8 * 4)); CK(cudaMalloc(&dC, 128 * 4)); CK(cudaMalloc(&dD, 128 * 4));
  CK(cudaMemcpy(dA, A.data(), 16 * K * 4, cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dB, B.data(), K * 8 * 4, cudaMemcpyHostToDevice));
  CK(cudaMemcpy(dC, C.data(), 128 * 4, cudaMemcpyHostToDevice));
  mma_k<<<1, 32>>>(kind, dA, dB, dC, dD);
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  std::vector<uint32_t> D(128);
  CK(cudaMemcpy(D.data(), dD, 128 * 4, cudaMemcpyDeviceToHost));
  cudaFree(dA); cudaFree(dB); cudaFree(dC); cudaFree(dD);
  return D;
}

struct Probe { int kind; const char* what; double c; std::vector<int> k; std::vector<double> a, b; };

int main() {
  setvbuf(stdout, nullptr, _IOLBF, 0);
  // Layout self-check: small integers, exact under every datapath (f16 sums stay below 2048).
  unsigned seed = 1;
  auto rnd = [&]() { seed = seed * 1664525u + 1013904223u; return (int)((seed >> 16) % 9) - 4; };
  for (int kind = 0; kind < 4; kind++) {
    const int K = Kof(kind);
    std::vector<double> a(16 * K), b(K * 8), c(128);
    for (auto& x : a) x = rnd();
    for (auto& x : b) x = rnd();
    for (auto& x : c) x = rnd();
    std::vector<uint32_t> A(16 * K), B(K * 8), C(128);
    for (int i = 0; i < 16 * K; i++) A[i] = enc(a[i], infmt(kind));
    for (int i = 0; i < K * 8; i++) B[i] = enc(b[i], infmt(kind));
    for (int i = 0; i < 128; i++) C[i] = enc(c[i], outfmt(kind));
    const std::vector<uint32_t> D = run(kind, A, B, C);
    int bad = 0;
    for (int m = 0; m < 16; m++) for (int n = 0; n < 8; n++) {
      double s = c[m * 8 + n];
      for (int k = 0; k < K; k++) s += a[m * K + k] * b[k * 8 + n];
      bad += dec(D[m * 8 + n], outfmt(kind)) != s;
    }
    printf("layout-check %-8s %d/128 mismatches\n", kname[kind], bad);
    if (bad) { printf("VERDICT SETUP_FAILED\n"); return 0; }
  }

  auto pw = [](int e) { return ldexp(1.0, e); };
  std::vector<Probe> probes = {
    // f16 accumulator (128 corpus sites use mma.sync ... .f16.f16.f16.f16)
    {F16F16, "f16 D: C=1 + 1.5*2^-11 (RNE gives 1+2^-10, RZ gives 1)", 1.0, {3}, {1.5 * pw(-5)}, {pw(-6)}},
    {F16F16, "f16 D: C=-1 - 1.5*2^-11 (mirror)", -1.0, {3}, {-1.5 * pw(-5)}, {pw(-6)}},
    {F16F16, "f16 D: C=1 + 2^-11 + 2^-25 (L041: inside 25-bit window)", 1.0, {2, 9}, {1.0, pw(-12)}, {pw(-11), pw(-13)}},
    {F16F16, "f16 D: C=1 + 2^-11 + 2^-26 (below the window)", 1.0, {2, 9}, {1.0, pw(-13)}, {pw(-11), pw(-13)}},
    {F16F16, "f16 D: 16 x 256*256 = 2^20 (L215 overflow)", 0.0,
     {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15}, std::vector<double>(16, 256.0), std::vector<double>(16, 256.0)},
    {F16F16, "f16 D: 1.5*2^-25 (subnormal f16 result)", 0.0, {5}, {1.5 * pw(-13)}, {pw(-12)}},
    // subnormal inputs (PTX S:34262 leaves their handling unspecified)
    {F16F32, "f16 in: 2^-20 (subnormal) x 2^15 (L250)", 0.0, {0}, {pw(-20)}, {pw(15)}},
    {F16F32, "f16 in: 2^-24 (subnormal) x 2^15 + 1.5*2^-12 x 2^-12", 0.0, {1, 6}, {pw(-24), 1.5 * pw(-12)}, {pw(15), pw(-12)}},
    {BF16F32, "bf16 in: 2^-130 (subnormal) x 2^100 + 1.5*2^-26 x 2^-25", 0.0, {4, 11}, {pw(-130), 1.5 * pw(-26)}, {pw(100), pw(-25)}},
    {TF32F32, "tf32 in: 2^-130 (subnormal) x 2^100 + 1.5*2^-26 x 2^-25", 0.0, {2, 5}, {pw(-130), 1.5 * pw(-26)}, {pw(100), pw(-25)}},
    // tf32 operand registers holding full f32 values (PTX S:3458-3464: tf32 layout implementation defined)
    {TF32F32, "tf32 A = 1+2^-11+2^-20 as f32 bits, B = 1", 0.0, {1}, {1.0 + pw(-11) + pw(-20)}, {1.0}},
    {TF32F32, "tf32 A = 1+2^-11 (tie) as f32 bits, B = 1", 0.0, {1}, {1.0 + pw(-11)}, {1.0}},
    {TF32F32, "tf32 A = 1, B = 1+2^-11+2^-20 as f32 bits", 0.0, {6}, {1.0}, {1.0 + pw(-11) + pw(-20)}},
    {TF32F32, "tf32 A = -(1+2^-11+2^-20), B = 1", 0.0, {1}, {-(1.0 + pw(-11) + pw(-20))}, {1.0}},
  };

  int total = 0, match_sim = 0;
  std::vector<int> off_sim;
  for (size_t pi = 0; pi < probes.size(); pi++) {
    const Probe& p = probes[pi];
    const int K = Kof(p.kind);
    for (int shift = 0; shift < 2; shift++) {  // same terms in two K-slot placements
      std::vector<uint32_t> A(16 * K, 0u), B(K * 8, 0u), C(128, 0u);
      std::vector<double> av(K, 0.0), bv(K, 0.0);
      for (size_t j = 0; j < p.k.size(); j++) {
        const int k = (p.k[j] + shift * (K / 2)) % K;
        av[k] = p.a[j]; bv[k] = p.b[j];
      }
      for (int k = 0; k < K; k++) { A[k] = enc(av[k], infmt(p.kind)); B[k * 8] = enc(bv[k], infmt(p.kind)); }
      C[0] = enc(p.c, outfmt(p.kind));
      const std::vector<uint32_t> D = run(p.kind, A, B, C);
      const Fmt of = outfmt(p.kind);
      const double got = dec(D[0], of), sim = mmasim(p.kind, av, bv, p.c), seq = seq_rn(p.kind, av, bv, p.c);
      const long double ex = exact_sum(av, bv, p.c);
      const double exn = p.kind == F16F16 ? rne16((double)ex) : rn32((double)ex);
      const double exz = p.kind == F16F16 ? rz16((double)ex) : rz32((double)ex, true);
      auto same = [](double x, double y) { return x == y || (std::isnan(x) && std::isnan(y)); };
      const bool zeroRest = std::all_of(D.begin() + 1, D.end(), [&](uint32_t v) { return dec(v, of) == 0; });
      total++;
      if (same(got, sim) && zeroRest) match_sim++; else off_sim.push_back((int)pi);
      printf("#%-2zu %-8s s%d %-62s got 0x%08x %-14a | mma-sim %-14a %s exactRN %-14a %s exactRZ %-14a %s seqRN %-14a %s%s\n",
             pi, kname[p.kind], shift, p.what, D[0], got, sim, same(got, sim) ? "=" : " ", exn, same(got, exn) ? "=" : " ",
             exz, same(got, exz) ? "=" : " ", seq, same(got, seq) ? "=" : " ", zeroRest ? "" : "  [other outputs nonzero]");
    }
  }

  // cvt.rna.tf32.f32 output bits, then the same bits as an MMA operand.
  const double cv[6] = {1.0 + pw(-11), 1.0 + pw(-11) + pw(-20), 1.0 + pw(-12), -(1.0 + pw(-11)), pw(-130) + pw(-140), 1.0 + pw(-11) + pw(-13)};
  std::vector<uint32_t> cin(6), cout_(6);
  for (int i = 0; i < 6; i++) cin[i] = enc(cv[i], FS);
  uint32_t *di, *dout;
  CK(cudaMalloc(&di, 6 * 4)); CK(cudaMalloc(&dout, 6 * 4));
  CK(cudaMemcpy(di, cin.data(), 24, cudaMemcpyHostToDevice));
  cvt_tf32_k<<<1, 32>>>(di, dout, 6);
  CK(cudaGetLastError()); CK(cudaDeviceSynchronize());
  CK(cudaMemcpy(cout_.data(), dout, 24, cudaMemcpyDeviceToHost));
  for (int i = 0; i < 6; i++) {
    // RNA to 10 mantissa bits, written as f32 bits with the low 13 bits zero (one plausible layout)
    const uint32_t x = cin[i], rna = ((x + 0x1000u) & 0xffffe000u);
    std::vector<uint32_t> A(16 * 8, 0u), B(8 * 8, 0u), C(128, 0u);
    A[0] = cout_[i]; B[0] = enc(1.0, FS);
    const std::vector<uint32_t> D = run(TF32F32, A, B, C);
    printf("cvt.rna.tf32.f32 in 0x%08x -> 0x%08x (f32-bits RNA would be 0x%08x %s) ; as mma operand x 1 -> 0x%08x %a\n",
           x, cout_[i], rna, cout_[i] == rna ? "=" : "differs", D[0], dec(D[0], FS));
  }

  printf("SUMMARY probes=%d match_mma_sim=%d", total, match_sim);
  if (!off_sim.empty()) {
    printf(" differ:");
    for (size_t i = 0; i < off_sim.size(); i++) if (i == 0 || off_sim[i] != off_sim[i - 1]) printf(" #%d", off_sim[i]);
  }
  printf("\nVERDICT %s\n", match_sim == total ? "ALL_MATCH_MMA_SIM" : "SOME_DIFFER_FROM_MMA_SIM (read the rows above)");
  return 0;
}
