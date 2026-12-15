// fa4-error check: the kernel's O and LSE (run.cpp's dump) against Statement.lean's exact attention, element by element,
// on the CPU. Read the record's README (hardware/b300-2026-12-14/T1552/README.md) first.
// usage: check <dir> [threads]   writes dir/result.txt (key=value) and dir/worst.txt
//   FA4E_CAL=<f> (the comparator's calibration): each written, finite word in scope is replaced by the reference plus
//   or minus f times its bound (sign alternating by element), rounded to .f16 (O) or .f32 (LSE), before the comparison:
//   on T1552's gauss-q1000-k1000 calibration, f = 1.5 must flag every word, f = 0.5 none.
//   Calibration output names have -cal<f> before the extension.
//   FA4E_WIDE=1 computes every score and size in __int128 (the path heads with large inputs take), to compare with int64.
//   FA4E_RATIOS=1 saves the paired O ratios as float arrays o-column.f32 and o-weighted.f32 for pooling runs.
// The O verdict and calibration use errorO. o_column_ratio_* uses the older epsO bound on the same words.
// Also reported are the O words equal to the reference rounded to .f16 (`rounded`) and LSE's largest error
// in units in the last place of the reference's .f32.
// Exit 5 on a violation, 4 on an unwritten or undecided element, 3 if run.cpp reported a failure, else 0.
//
// Statement.lean (Lachesis/Tests/FA4/Output/Statement.lean), on the inputs' decoded .f16 values and the decoded .f32
// scale c (parameter 9):
//   score(i,j) = sum_k Q[i,k] K[j,k]                         exact: every .f16 is an integer count of 2^-24, so the
//   size(i,j)  = sum_k charge(Q[i,k]) charge(K[j,k])         sums are integers of 2^-48, in int64 (or __int128)
//   charge(x)  = 0 if x = 0 else max(|x|, 2^-14)
//   weight     = 2^(c score);  attnO(i,e) = sum_j w V[j,e] / sum_j w;  attnL(i) = ln sum_j w   (j < sk)
//   kappa(i)   = max_j c size(i,j) (the row's exact maximum, the smallest kappa the premise admits)
//   A(i,e)     = sum_j w |V[j,e]| / sum_j w     M(e) = max_j |V[j,e]| (j < sk)
//   keys = ceil(sk/128)      errorO = (3/2^11 + (keys + kappa)/2^17) A + 5 keys/2^20 M + 2^-25
//   epsO = 3/2^11 + (2 keys + kappa)/2^17      epsL = 1/2^13 + keys/2^19 + kappa/2^18
//   OBound: |O - attnO| <= errorO    LBound: |LSE - attnL| <= epsL + |attnL|/2^22    both for kappa <= 2^10
// The reference's weights, sums and logs are float64; refErr bounds their error (README, "The reference"), and an
// element counts as a violation only if err - refErr exceeds the bound by its own rounding margin, as within it only if
// err + refErr is below it by that margin; anything between is `undecided`.
#include "common.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <iomanip>
#include <iostream>
#include <limits>
#include <mutex>

using namespace fa4e;

namespace {
inline std::int64_t iabs(std::int64_t x) { return x < 0 ? -x : x; }
constexpr double u = 0x1.0p-53;  // float64's unit roundoff
inline double gammaN(double n) { return n * u / (1 - n * u); }

struct Worst {
    double ratio = -1, err = 0, ref = 0, got = 0, kappa = 0, M = 0;
    unsigned b = 0, h = 0, i = 0, e = 0;
    double A = 0;
};

struct Stats {
    std::size_t checked = 0, unwritten = 0, nonfinite = 0, violations = 0, undecided = 0, outOfScope = 0, rounded = 0;
    double maxErr = 0, maxErrOverM = 0, maxRefErr = 0, maxUlps = 0;
    Worst worst;
    std::vector<float> ratios, columnRatios;
    double columnMax = 0;
    std::vector<Worst> top;  // the largest ratios
    void note(const Worst& w) {
        if (w.ratio > worst.ratio) worst = w;
        top.push_back(w);
        if (top.size() > 64) {
            std::nth_element(top.begin(), top.begin() + 16, top.end(), [](const Worst& a, const Worst& b) { return a.ratio > b.ratio; });
            top.resize(16);
        }
    }
    void merge(Stats& o) {
        checked += o.checked, unwritten += o.unwritten, nonfinite += o.nonfinite, violations += o.violations;
        undecided += o.undecided, outOfScope += o.outOfScope, rounded += o.rounded;
        maxErr = std::max(maxErr, o.maxErr), maxErrOverM = std::max(maxErrOverM, o.maxErrOverM);
        maxUlps = std::max(maxUlps, o.maxUlps);
        maxRefErr = std::max(maxRefErr, o.maxRefErr);
        if (o.worst.ratio > worst.ratio) worst = o.worst;
        ratios.insert(ratios.end(), o.ratios.begin(), o.ratios.end());
        columnRatios.insert(columnRatios.end(), o.columnRatios.begin(), o.columnRatios.end());
        columnMax = std::max(columnMax, o.columnMax);
        for (auto& w : o.top) note(w);
    }
};

double percentile(std::vector<float>& v, double p) {
    if (v.empty()) return NAN;
    const std::size_t k = std::min(v.size() - 1, std::size_t(std::ceil(p * v.size())) - (p > 0 ? 1 : 0));
    std::nth_element(v.begin(), v.begin() + k, v.end());
    return v[k];
}

// the unit in the last place of x's format: .f32 here (24 bits, smallest 2^-149)
inline double ulp(double x, int digits, int minExp) {
    int e2;
    std::frexp(x, &e2);
    return x == 0 ? std::ldexp(1.0, minExp) : std::ldexp(1.0, std::max(e2 - digits, minExp));
}

template <class Acc>
inline Acc dot(const std::int64_t* a, const std::int64_t* b) {
    Acc s = 0;
    for (unsigned k = 0; k < kDim; ++k) s += Acc(a[k]) * Acc(b[k]);
    return s;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "usage: check <dir> [threads]\n";
        return 2;
    }
    const std::string dir = argv[1];
    const unsigned threads = argc > 2 ? std::stoul(argv[2]) : 32;
    const char* calEnv = std::getenv("FA4E_CAL");
    const double cal = calEnv ? std::stod(calEnv) : 0;
    auto meta = readMeta(dir + "/meta.txt");
    const unsigned sq = std::stoul(meta["sq"]), sk = std::stoul(meta["sk"]), nh = std::stoul(meta["nh"]),
                   nb = std::stoul(meta["nb"]);
    const double c = f32Of(std::uint32_t(std::stoul(meta["scale_bits"], nullptr, 16)));
    const std::size_t nQ = std::size_t(sq) * kDim * nh * nb, nKV = std::size_t(sk) * kDim * nh * nb, nL = std::size_t(sq) * nh * nb;
    const auto q = readArray<std::uint16_t>(dir + "/q.u16", nQ), k = readArray<std::uint16_t>(dir + "/k.u16", nKV),
               v = readArray<std::uint16_t>(dir + "/v.u16", nKV), o = readArray<std::uint16_t>(dir + "/o.u16", nQ);
    const auto lse = readArray<std::uint32_t>(dir + "/lse.u32", nL);

    // Values: the scale positive and finite, every input finite, |V| <= 2^15, 1 <= sk <= 2^20
    if (!(c > 0 && std::isfinite(c))) throw std::runtime_error("Values.scale");
    for (auto w : q) f16Units(w);
    for (auto w : k) f16Units(w);
    for (auto w : v)
        if (!(std::fabs(f16Value(w)) <= 32768.0)) throw std::runtime_error("Values.finite or Values.magnitude");
    if (sk < 1 || sk > (1u << 20)) throw std::runtime_error("Values.keys");

    const double keys = double((sk + 127) / 128);
    // the scope kappa <= 2^10 decided exactly: c = mc 2^ec, kappa = mc zmax 2^(ec - 48) <= 2^10 iff mc zmax <= 2^(58 - ec)
    int e2;
    const double fc = std::frexp(c, &e2);
    const unsigned __int128 mc = (unsigned __int128)std::ldexp(fc, 24);
    const int shift = 58 - (e2 - 24);
    if (shift < 0 || shift > 126 || double(mc) != std::ldexp(fc, 24)) throw std::runtime_error("scale outside the exact scope test");
    const unsigned __int128 scopeLimit = (unsigned __int128)1 << shift;
    const bool forceWide = std::getenv("FA4E_WIDE") != nullptr;
    const double ln2 = std::log(2.0);
    Stats so, sl;
    double kMin = INFINITY, kMax = 0, kMinIn = INFINITY, kMaxIn = 0;
    std::size_t wide = 0;
    std::mutex mu;

    std::vector<std::int64_t> Ku(std::size_t(sk) * kDim), Kc(std::size_t(sk) * kDim);
    std::vector<double> Vd(std::size_t(sk) * kDim);
    for (unsigned b = 0; b < nb; ++b)
        for (unsigned h = 0; h < nh; ++h) {
            std::int64_t maxQ = 1024, maxK = 1024;  // largest charge in units of 2^-24 (charge >= 2^-14 = 1024 units)
            std::array<double, kDim> M{};
            for (unsigned j = 0; j < sk; ++j)
                for (unsigned kk = 0; kk < kDim; ++kk) {
                    const std::size_t s = at(sk, nh, b, h, j, kk);
                    const std::int64_t x = f16Units(k[s]);
                    Ku[std::size_t(j) * kDim + kk] = x;
                    Kc[std::size_t(j) * kDim + kk] = x == 0 ? 0 : std::max<std::int64_t>(iabs(x), 1024);
                    maxK = std::max(maxK, iabs(x));
                    const double vv = f16Value(v[s]);
                    Vd[std::size_t(j) * kDim + kk] = vv;
                    M[kk] = std::max(M[kk], std::fabs(vv));
                }
            for (unsigned i = 0; i < sq; ++i)
                for (unsigned kk = 0; kk < kDim; ++kk) maxQ = std::max(maxQ, iabs(f16Units(q[at(sq, nh, b, h, i, kk)])));
            // int64 holds every partial sum when 128 maxQ maxK < 2^63
            const bool narrow = !forceWide && (unsigned __int128)maxQ * (unsigned __int128)maxK * 128 < ((unsigned __int128)1 << 63);
            if (!narrow) ++wide;

            parallelFor(sq, threads, [&](std::size_t lo, std::size_t hi) {
                Stats to, tl;
                double tkMin = INFINITY, tkMax = 0, tkMinIn = INFINITY, tkMaxIn = 0;
                std::vector<double> t(sk);
                std::array<std::int64_t, kDim> qu{}, qc{};
                std::array<double, kDim> N{}, X{};
                for (std::size_t i = lo; i < hi; ++i) {
                    for (unsigned kk = 0; kk < kDim; ++kk) {
                        qu[kk] = f16Units(q[at(sq, nh, b, h, unsigned(i), kk)]);
                        qc[kk] = qu[kk] == 0 ? 0 : std::max<std::int64_t>(iabs(qu[kk]), 1024);
                    }
                    // exact scores and sizes (integers of 2^-48); t = c * score, rounded twice
                    double T = -INFINITY, tau = 0;
                    __int128 zmax = 0;
                    for (unsigned j = 0; j < sk; ++j) {
                        const std::int64_t* kr = &Ku[std::size_t(j) * kDim];
                        const std::int64_t* kc = &Kc[std::size_t(j) * kDim];
                        double s;
                        __int128 z;
                        if (narrow) {
                            s = double(dot<std::int64_t>(qu.data(), kr));
                            z = dot<std::int64_t>(qc.data(), kc);
                        } else {
                            s = double(dot<__int128>(qu.data(), kr));
                            z = dot<__int128>(qc.data(), kc);
                        }
                        t[j] = c * (s * 0x1.0p-48);
                        T = std::max(T, t[j]);
                        tau = std::max(tau, std::fabs(t[j]));
                        zmax = std::max(zmax, z);
                    }
                    const double kappa = c * (double(zmax) * 0x1.0p-48);
                    tkMin = std::min(tkMin, kappa), tkMax = std::max(tkMax, kappa);
                    // weights 2^(t - T), their sum and the weighted V columns
                    double S = 0;
                    N.fill(0);
                    X.fill(0);
                    for (unsigned j = 0; j < sk; ++j) {
                        const double w = std::exp2(t[j] - T);
                        S += w;
                        const double* vr = &Vd[std::size_t(j) * kDim];
                        for (unsigned e = 0; e < kDim; ++e) {
                            const double product = w * vr[e];
                            N[e] += product;
                            X[e] += std::fabs(product);
                        }
                    }
                    // the reference's error (README): exponents, exp2 (2 ulp), the sums
                    const double tauX = tau * (1 + 4 * u);
                    const double ew = (4.3 * tauX + 4.01) * u;
                    const double a = ew + gammaN(sk + 1.0) * (1 + ew), bb = ew + gammaN(double(sk)) * (1 + ew);
                    const double relO = (a + bb + u * (1 + a + bb)) / (1 - bb) * (1 + 1e-6);
                    const double logS = std::log(S);
                    const double L = T * ln2 + logS;
                    const double refL = 2.9 * u * tauX + bb / (1 - bb) + 2 * u * std::fabs(logS) + u * std::fabs(L) + 1e-300;
                    const bool inScope = mc * (unsigned __int128)zmax <= scopeLimit;
                    if (inScope) tkMinIn = std::min(tkMinIn, kappa), tkMaxIn = std::max(tkMaxIn, kappa);
                    // O
                    const double eO = 3.0 / 2048 + (keys + kappa) / 131072;
                    const double epsO = 3.0 / 2048 + (2 * keys + kappa) / 131072;
                    for (unsigned e = 0; e < kDim; ++e) {
                        const std::uint16_t word = o[at(sq, nh, b, h, unsigned(i), e)];
                        if (word == kSentO) {
                            ++to.unwritten;
                            continue;
                        }
                        double got = f16Value(word);
                        if (!std::isfinite(got)) {
                            ++to.nonfinite;
                            if (inScope) ++to.violations;  // OBound asks a finite word
                            continue;
                        }
                        if (!inScope) {
                            ++to.outOfScope;
                            continue;
                        }
                        const double ref = N[e] / S;
                        const double A = X[e] / S;
                        const double B = eO * A + (5 * keys / 1048576) * M[e] + 0x1.0p-25;
                        const double columnB = epsO * M[e] + 0x1.0p-25;
                        if (calEnv) got = f16Value(f16Round(ref + ((i + e) % 2 ? cal : -cal) * B));
                        const double err = std::fabs(got - ref);
                        const double refErr = relO * M[e] + 4.0 * sk * 0x1.0p-1074 * M[e];
                        // A is the same reference calculation on |V|, so refErr bounds its error too.
                        // Include it in B's margin along with the rounded coefficient and kappa.
                        const double mB = 12 * u * B + eO * refErr + 2.01 * u * kappa * (A + refErr) / 131072;
                        const double lower = err * (1 - 2 * u) - refErr, upper = err * (1 + 2 * u) + refErr;
                        ++to.checked;
                        if (lower > B + mB) ++to.violations;
                        else if (!(upper <= B - mB)) ++to.undecided;
                        to.maxErr = std::max(to.maxErr, err);
                        if (M[e] > 0) to.maxErrOverM = std::max(to.maxErrOverM, err / M[e]);
                        to.maxRefErr = std::max(to.maxRefErr, refErr);
                        to.rounded += !calEnv && word == f16Round(ref);
                        const double ratio = err / B, columnRatio = err / columnB;
                        to.ratios.push_back(float(ratio));
                        to.columnRatios.push_back(float(columnRatio));
                        to.columnMax = std::max(to.columnMax, columnRatio);
                        to.note({ratio, err, ref, got, kappa, M[e], b, h, unsigned(i), e, A});
                    }
                    // LSE
                    const std::uint32_t lw = lse[(std::size_t(b) * nh + h) * sq + i];
                    if (lw == kSentL) {
                        ++tl.unwritten;
                    } else {
                        double got = f32Of(lw);
                        if (!std::isfinite(got)) {
                            ++tl.nonfinite;
                            if (inScope) ++tl.violations;
                        } else if (!inScope) {
                            ++tl.outOfScope;
                        } else {
                            const double B = 1.0 / 8192 + keys / 524288 + kappa / 262144 + std::fabs(L) / 4194304;
                            if (calEnv) got = double(float(L + (i % 2 ? cal : -cal) * B));
                            const double err = std::fabs(got - L);
                            const double mB = 8 * u * B + 2.01 * u * kappa / 262144 + refL / 4194304;
                            const double lower = err * (1 - 2 * u) - refL, upper = err * (1 + 2 * u) + refL;
                            ++tl.checked;
                            if (lower > B + mB) ++tl.violations;
                            else if (!(upper <= B - mB)) ++tl.undecided;
                            tl.maxErr = std::max(tl.maxErr, err);
                            tl.maxRefErr = std::max(tl.maxRefErr, refL);
                            tl.maxUlps = std::max(tl.maxUlps, err / ulp(L, 24, -149));
                            const double ratio = err / B;
                            tl.ratios.push_back(float(ratio));
                            tl.note({ratio, err, L, got, kappa, 0, b, h, unsigned(i), 0});
                        }
                    }
                }
                std::lock_guard<std::mutex> lock(mu);
                so.merge(to);
                sl.merge(tl);
                kMin = std::min(kMin, tkMin), kMax = std::max(kMax, tkMax);
                kMinIn = std::min(kMinIn, tkMinIn), kMaxIn = std::max(kMaxIn, tkMaxIn);
            });
        }

    const std::string tag = calEnv ? std::string("-cal") + calEnv : "";
    // percentile uses nth_element, so write paired data before computing quantiles.
    if (std::getenv("FA4E_RATIOS")) {
        writeArray(dir + "/o-column" + tag + ".f32", so.columnRatios);
        writeArray(dir + "/o-weighted" + tag + ".f32", so.ratios);
    }
    std::ostringstream r;
    r << std::setprecision(6);
    for (auto& m : meta) r << m.first << '=' << m.second << '\n';
    r << "kappa_min=" << kMin << "\nkappa_max=" << kMax << "\nkappa_min_in_scope=" << kMinIn << "\nkappa_max_in_scope=" << kMaxIn
      << "\nwide_heads=" << wide << "\nepsO_floor=" << 3.0 / 2048 + 2 * keys / 131072 << '\n';
    const auto report = [&](const char* name, Stats& s) {
        r << name << "_checked=" << s.checked << '\n' << name << "_unwritten=" << s.unwritten << '\n' << name
          << "_nonfinite=" << s.nonfinite << '\n' << name << "_out_of_scope=" << s.outOfScope << '\n' << name
          << "_violations=" << s.violations << '\n' << name << "_undecided=" << s.undecided << '\n' << name
          << "_max_err=" << s.maxErr << '\n' << name << "_max_ref_err=" << s.maxRefErr << '\n';
        if (std::string(name) == "o")
            r << "o_max_err_over_M=" << s.maxErrOverM << "\no_rounded=" << s.rounded << "\no_rounded_fraction="
              << (s.checked ? double(s.rounded) / s.checked : NAN) << '\n';
        else
            r << "lse_max_ulps=" << s.maxUlps << '\n';
        r << name << "_ratio_p50=" << percentile(s.ratios, 0.5) << '\n' << name << "_ratio_p99=" << percentile(s.ratios, 0.99)
          << '\n' << name << "_ratio_max=" << s.worst.ratio << '\n';
        const Worst& w = s.worst;
        r << name << "_worst=b" << w.b << ",h" << w.h << ",i" << w.i << (std::string(name) == "o" ? ",e" + std::to_string(w.e) : "")
          << ",err=" << w.err << ",ref=" << std::setprecision(12) << w.ref << ",got=" << w.got << std::setprecision(6)
          << ",kappa=" << w.kappa;
        if (std::string(name) == "o") r << ",M=" << w.M << ",A=" << w.A;
        r << '\n';
    };
    report("o", so);
    r << "o_column_ratio_p50=" << percentile(so.columnRatios, 0.5)
      << "\no_column_ratio_p99=" << percentile(so.columnRatios, 0.99)
      << "\no_column_ratio_max=" << so.columnMax << '\n';
    report("lse", sl);
    std::ofstream(dir + "/result" + tag + ".txt") << r.str();
    std::ofstream worst(dir + "/worst" + tag + ".txt");
    worst << std::setprecision(12);
    for (auto* s : {&so, &sl}) {
        std::sort(s->top.begin(), s->top.end(), [](const Worst& a, const Worst& b) { return a.ratio > b.ratio; });
        for (std::size_t n = 0; n < std::min<std::size_t>(16, s->top.size()); ++n) {
            const Worst& w = s->top[n];
            worst << (s == &so ? "O" : "LSE") << " ratio=" << w.ratio << " b=" << w.b << " h=" << w.h << " i=" << w.i
                  << " e=" << w.e << " err=" << w.err << " ref=" << w.ref << " got=" << w.got << " kappa=" << w.kappa
                  << " M=" << w.M;
            if (s == &so) worst << " A=" << w.A;
            worst << '\n';
        }
    }
    std::cout << r.str();
    return (so.violations || sl.violations) ? 5 : (so.unwritten || sl.unwritten || so.undecided || sl.undecided) ? 4
           : meta["run_status"] != "0" ? 3 : 0;
}
