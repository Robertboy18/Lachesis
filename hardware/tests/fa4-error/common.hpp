// fa4-error: what run.cpp and check.cpp share. The launch follows Contract.launch (Lachesis/Tests/FA4/Contract.lean),
// the reference Statement.lean (Lachesis/Tests/FA4/Output/Statement.lean); the record's README explains both.
#pragma once

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <functional>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <vector>

namespace fa4e {

constexpr unsigned kDim = 128;  // head dimension, axis 0 of every map (Contract.tensor)

// ---- .f16 and .f32 bits ----

// The value of .f16 bits (Statement.val f16): exact in double.
inline double f16Value(std::uint16_t h) {
    const int e = (h >> 10) & 31, m = h & 1023;
    double v = e == 0 ? std::ldexp(double(m), -24) : e == 31 ? (m ? NAN : INFINITY) : std::ldexp(double(m + 1024), e - 25);
    return (h & 0x8000) ? -v : v;
}

// A finite .f16 as an integer count of 2^-24 (every finite .f16 is one): |result| < 2^40.
inline std::int64_t f16Units(std::uint16_t h) {
    const int e = (h >> 10) & 31, m = h & 1023;
    if (e == 31) throw std::runtime_error("nonfinite .f16 input");
    const std::int64_t u = e == 0 ? m : std::int64_t(m + 1024) << (e - 1);
    return (h & 0x8000) ? -u : u;
}

// Round a double to the nearest .f16, ties to even (inputs are generated in range; overflow gives infinity).
inline std::uint16_t f16Round(double x) {
    const std::uint16_t sign = std::signbit(x) ? 0x8000 : 0;
    const double a = std::fabs(x);
    if (std::isnan(a)) return 0x7e00;
    if (a == 0) return sign;
    int e2;
    std::frexp(a, &e2);  // a = f * 2^e2, f in [0.5, 1)
    int E = e2 - 1;      // a in [2^E, 2^(E+1))
    const int q = E < -14 ? -24 : E - 10;
    const double r = std::nearbyint(std::ldexp(a, -q));  // round to nearest even (default mode)
    std::uint32_t m = std::uint32_t(r);
    if (q == -24) return std::uint16_t(sign | m);  // m = 1024 is the smallest normal, encoded the same way
    if (m == 2048) {
        m = 1024;
        ++E;
    }
    if (E > 15) return std::uint16_t(sign | 0x7c00);
    return std::uint16_t(sign | ((E + 15) << 10) | (m - 1024));
}

inline float f32Of(std::uint32_t w) {
    float f;
    std::memcpy(&f, &w, 4);
    return f;
}
inline std::uint32_t bitsOf(float f) {
    std::uint32_t w;
    std::memcpy(&w, &f, 4);
    return w;
}

// The scale FA4's host passes as parameter 9: softmax_scale * log2(e) in Python floats, rounded to Float32
// (flash_attn/cute/utils.py compute_softmax_scale_log2, softmax_scale = 1/sqrt(head_dim)).
inline float hostScale() { return float((1.0 / std::sqrt(double(kDim))) * 1.4426950408889634); }

// ---- the sentinels written before each launch ----
constexpr std::uint16_t kSentO = 0x7dea;        // an .f16 NaN the kernel cannot produce from finite inputs
constexpr std::uint32_t kSentL = 0x7fad0badu;   // an .f32 NaN
constexpr std::size_t kGuard = 65536;           // guard bytes before and after O and LSE

// ---- Contract.divider: the round-up divider of n, as parameters 12 and 14 hold it ----
inline unsigned ceilLog2(std::uint32_t n) { return n <= 1 ? 0 : 32 - __builtin_clz(n - 1); }
struct Divider {
    std::uint32_t n, mult;
    std::uint8_t s1, s2, pad[2];
};
static_assert(sizeof(Divider) == 12, "parameter 12 and 14 are 12 bytes");
inline Divider divider(std::uint32_t n) {
    const unsigned l = ceilLog2(n);
    Divider d{};
    d.n = n;
    d.mult = std::uint32_t((std::uint64_t(1) << 32) * ((std::uint64_t(1) << l) - n) / n + 1);
    d.s1 = std::uint8_t(l < 1 ? l : 1);
    d.s2 = std::uint8_t(l == 0 ? 0 : l - 1);
    return d;
}
// Contract.quot: the kernel's quotient (K:fa4-1cta:209-213).
inline std::uint64_t quot(const Divider& d, std::uint64_t x) {
    const std::uint64_t t = (x * d.mult) >> 32;
    return (t + ((x - t) >> d.s1)) >> d.s2;
}

// ---- inputs ----

inline std::uint64_t mix(std::uint64_t x) {
    x += 0x9e3779b97f4a7c15ull;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ull;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebull;
    return x ^ (x >> 31);
}
inline std::uint64_t key(std::uint64_t seed, unsigned t, unsigned b, unsigned h, std::uint64_t r, unsigned k, unsigned salt = 0) {
    std::uint64_t z = mix(seed * 0x100000001b3ull + t);
    z = mix(z ^ (std::uint64_t(b) << 40) ^ (std::uint64_t(h) << 20) ^ salt);
    return mix(z ^ (r << 8) ^ k);
}
inline double uniform(std::uint64_t z) { return (double(z >> 11) + 0.5) * 0x1.0p-53; }  // (0, 1)
inline double gauss(std::uint64_t z) {
    const double u1 = uniform(mix(z)), u2 = uniform(mix(z ^ 0x5bd1e995ull));
    return std::sqrt(-2.0 * std::log(u1)) * std::cos(6.283185307179586 * u2);
}

enum Tensor : unsigned { Q = 0, K = 1, V = 2 };

// The families (README): each gives element (t, b, h, row, k) as a double rounded to .f16.
//   gauss    Q, K, V ~ N(0, 1)
//   large    Q, K ~ U(-8, 8), V ~ N(0, 1) (kappa about 260-370; its ceiling, c * 128 * 64 = 1044.6, is never approached)
//   qlarge   Q ~ U(-8, 8), K ~ N(0, 1), V ~ N(0, 1)
//   dominant Q rows = u + N(0, 1/16), u a +-1 vector per (b, h); K ~ N(0, 1) but one key per (b, h) equal to u; V ~ N(0, 1)
//   equal    Q ~ N(0, 1); every K row of a (b, h) the same N(0, 1) row (all scores of a row equal); V ~ N(0, 1)
//   outlier  Q, K, V ~ N(0, 1) but V's column 5 is N(0, 1) * 8000 clipped to 2^15, and column 77 holds 30000 at one key
//   zeroq    Q = 0 (every score 0, kappa 0), K, V ~ N(0, 1)
//   subnorm  Q, K: each element a random subnormal .f16 with probability 1/2, else N(0, 1); V ~ N(0, 1)
inline std::uint64_t specialKey(std::uint64_t seed, unsigned b, unsigned h, unsigned sk) {
    return mix(seed ^ 0xd0e1ull ^ (std::uint64_t(b) << 32) ^ h) % sk;
}
inline std::uint16_t element(const std::string& fam, std::uint64_t seed, unsigned t, unsigned b, unsigned h, unsigned r,
                             unsigned k, unsigned sk) {
    const std::uint64_t z = key(seed, t, b, h, r, k);
    const double g = gauss(z);
    if (fam == "gauss") return f16Round(g);
    if (fam == "large") return f16Round(t == V ? g : 16.0 * uniform(z) - 8.0);
    if (fam == "qlarge") return f16Round(t == Q ? 16.0 * uniform(z) - 8.0 : g);
    if (fam == "dominant") {
        const double u = (mix(key(seed, 9, b, h, 0, k)) & 1) ? 1.0 : -1.0;
        if (t == Q) return f16Round(u + 0.25 * g);
        if (t == K && r == specialKey(seed, b, h, sk)) return f16Round(u);
        return f16Round(g);
    }
    if (fam == "equal") return f16Round(t == K ? gauss(key(seed, t, b, h, 0, k)) : g);
    if (fam == "outlier") {
        if (t == V && k == 5) return f16Round(std::fmax(-32768.0, std::fmin(32768.0, 8000.0 * g)));
        if (t == V && k == 77 && r == specialKey(seed, b, h, sk)) return f16Round(30000.0);
        return f16Round(g);
    }
    if (fam == "zeroq") return t == Q ? 0 : f16Round(g);
    if (fam == "subnorm") {
        if (t != V && (mix(z ^ 0x77ull) & 1)) {
            const std::uint16_t m = std::uint16_t(1 + mix(z ^ 0x99ull) % 1023);
            return std::uint16_t(m | ((mix(z ^ 0xabull) & 1) ? 0x8000 : 0));
        }
        return f16Round(g);
    }
    throw std::runtime_error("unknown family " + fam);
}

// Contract.tensor's layout: element (k, row, h, b) at ((b * nh + h) * rows + row) * 128 + k, two bytes each.
inline std::size_t at(unsigned rows, unsigned nh, unsigned b, unsigned h, unsigned row, unsigned k) {
    return ((std::size_t(b) * nh + h) * rows + row) * kDim + k;
}

// body(lo, hi) on `threads` threads over [0, n).
inline void parallelFor(std::size_t n, unsigned threads, const std::function<void(std::size_t, std::size_t)>& body) {
    std::vector<std::thread> pool;
    for (unsigned w = 0; w < threads; ++w) {
        const std::size_t lo = n * w / threads, hi = n * (w + 1) / threads;
        if (lo < hi) pool.emplace_back(body, lo, hi);
    }
    for (auto& t : pool) t.join();
}

// ---- meta.txt: key=value lines ----
inline std::map<std::string, std::string> readMeta(const std::string& file) {
    std::ifstream in(file);
    if (!in) throw std::runtime_error("cannot read " + file);
    std::map<std::string, std::string> m;
    std::string line;
    while (std::getline(in, line)) {
        const auto eq = line.find('=');
        if (eq != std::string::npos) m[line.substr(0, eq)] = line.substr(eq + 1);
    }
    return m;
}

template <class T>
std::vector<T> readArray(const std::string& file, std::size_t count) {  // the file must hold exactly `count` elements
    std::vector<T> v(count);
    std::FILE* f = std::fopen(file.c_str(), "rb");
    if (!f || std::fread(v.data(), sizeof(T), count, f) != count || std::fgetc(f) != EOF)
        throw std::runtime_error("cannot read exactly " + std::to_string(count) + " elements from " + file);
    std::fclose(f);
    return v;
}
template <class T>
void writeArray(const std::string& file, const std::vector<T>& v) {
    std::FILE* f = std::fopen(file.c_str(), "wb");
    if (!f || std::fwrite(v.data(), sizeof(T), v.size(), f) != v.size()) throw std::runtime_error("cannot write " + file);
    std::fclose(f);
}

}  // namespace fa4e
