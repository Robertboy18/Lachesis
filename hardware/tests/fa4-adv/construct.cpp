// construct: write the adversarial inputs (T1552 layout: q.u16, k.u16, v.u16, meta.txt) for one construction.
//   construct <name> <outdir> [sk]
// Element (k, row, h, b) at ((b*nh + h)*rows + row)*128 + k. Every row of a head has the same q.
// Constructions (each head h an independent variant):
//   abs     sk=2:   Q = 0, V col e: key0 = (2e+1)*2^-24, key1 = 0 (O = a tie at (2e+1)*2^-25)
//   floor   sk=129 [X]: key 128 the reference (score -X/(2c)), block 0: all 128 keys at x just above (h0) / below (h1)
//                   the f16 midpoint 2^X*(1+2^-11) (hardware lanes 2^-21 clear); V col e: every key 1+(e+1)*2^-10
//   len     sk=n:   key n-1 dominant (score 64), others tiny: h0 x <= -25 (P <= 2^-25, p = 0);
//                   h1 P just below 1.5*2^-24 (p = 2^-24) except chain-0-low columns (8i) P = 2^-24*(1+1/16+)
//                   V col e: tiny keys M_h, dominant key M_h - e*ulp (tunes O's place on the grid);
//                   h2 (LSE, V = 0): l just above 2^11, every join with l rounding up half an ulp;
//                   h3 P just below (k3+1/2)*2^-24, V = 1 + j*2^-10 with k3*j = 511 (mod 512), r keys per MMA arranged for the RZ
//   okappa  sk=2:   key 0 = 4096 + lost positive tinies (+RZ), key 1 = 4096 + lost negative tinies; V +M, -M
//   lfloor  sk=129 [r shw]: key 128 the reference (score -r, default 16), block 0's emulated columns at the emulated ex2's worst point
//                   (x = 7.1006), hardware columns at score shw (default -32); V = 0
//   lkappa  sk=1:   one key, score 4096 (h0) / -4096 (h1) plus lost tinies (+RZ)
#include "fa4sim.hpp"
#include <cstdio>
#include <fstream>
#include <functional>
#include <map>
#include <string>
#include <sys/stat.h>
using namespace fa4sim;

static const float C = F(0x3e0293ee);
static std::uint16_t H(double v) { return f16RN(float(v)); }  // exact for the values used (checked below)
static std::uint16_t Hx(double v) {
    std::uint16_t h = f16RN(float(v));
    if (f16Val(h) != v) { std::fprintf(stderr, "not an f16: %.17g\n", v); std::exit(1); }
    return h;
}

struct Inputs {
    unsigned sq, sk, nh, nb = 1;
    std::vector<std::uint16_t> q, k, v;
    Inputs(unsigned sq_, unsigned sk_, unsigned nh_) : sq(sq_), sk(sk_), nh(nh_), q(size_t(sq_) * nh_ * 128, 0),
        k(size_t(sk_) * nh_ * 128, 0), v(size_t(sk_) * nh_ * 128, 0) {}
    std::uint16_t* Q(unsigned h, unsigned r) { return &q[(size_t(h) * sq + r) * 128]; }
    std::uint16_t* K(unsigned h, unsigned j) { return &k[(size_t(h) * sk + j) * 128]; }
    std::uint16_t* V(unsigned h, unsigned j) { return &v[(size_t(h) * sk + j) * 128]; }
    void setQ(unsigned h, const std::vector<std::uint16_t>& qq) { for (unsigned r = 0; r < sq; ++r) std::copy(qq.begin(), qq.end(), Q(h, r)); }
    void write(const std::string& dir, const std::string& name) {
        mkdir(dir.c_str(), 0755);
        auto wr = [&](const std::string& f, const std::vector<std::uint16_t>& a) {
            FILE* fp = std::fopen((dir + "/" + f).c_str(), "wb");
            std::fwrite(a.data(), 2, a.size(), fp);
            std::fclose(fp);
        };
        wr("q.u16", q); wr("k.u16", k); wr("v.u16", v);
        std::ofstream m(dir + "/meta.txt");
        m << "family=" << name << "\nsq=" << sq << "\nsk=" << sk << "\nnh=" << nh << "\nnb=" << nb << "\nscale_bits=0x3e0293ee\n";
    }
};

// score of q against k by D15 (the kernel's QK MMA)
static float score(const std::uint16_t* q, const std::uint16_t* k) {
    std::uint32_t acc = 0;
    Term ps[16];
    for (int t = 0; t < 8; ++t) {
        for (int i = 0; i < 16; ++i) ps[i] = mul(f16Term(q[16 * t + i]), f16Term(k[16 * t + i]));
        acc = chunk(acc, ps, 16);
    }
    return F(acc);
}

// k = (a, b, d) against q = (1, 1, 1): search f16 a, b, d near target score so that P = ex2(x), x = fma(s, C, off),
// satisfies ok(P, x), minimizing cost(P, x). emulatedLane selects the ex2 used.
struct Fine { std::uint16_t a, b, d; float s, x, P; double cost; };
static Fine findFine(double target, float off, bool emulatedLane, const std::function<bool(float, float)>& ok,
                     const std::function<double(float, float)>& cost) {
    std::vector<std::uint16_t> q(128, 0);
    q[0] = q[1] = q[2] = Hx(1.0);
    Fine best{0, 0, 0, 0, 0, 0, 1e300};
    auto step = [](std::uint16_t h, int d) {  // d f16 grid steps toward +infinity
        int o = (h & 0x8000) ? -int(h & 0x7fff) : int(h);
        o += d;
        return std::uint16_t(o < 0 ? (0x8000 | -o) : o);
    };
    auto fin = [](std::uint16_t h) { return ((h >> 10) & 31) != 31; };
    std::uint16_t a0 = H(target);
    for (int da = -2; da <= 2; ++da) {
        std::uint16_t a = step(a0, da);
        if (!fin(a)) continue;
        double r1 = target - f16Val(a);
        std::uint16_t b0 = H(r1);
        for (int db = -3; db <= 3; ++db) {
            std::uint16_t b = step(b0, db);
            if (!fin(b)) continue;
            double r2 = r1 - f16Val(b);
            std::uint16_t d0 = H(r2);
            for (int dd = -400; dd <= 400; ++dd) {
                std::uint16_t d = step(d0, dd);
                if (!fin(d)) continue;
                std::vector<std::uint16_t> k(128, 0);
                k[0] = a; k[1] = b; k[2] = d;
                float s = score(q.data(), k.data());
                float x = fmaRN(s, C, off);
                float P = emulatedLane ? ex2Emulated(x) : float(std::exp2(double(x)));
                if (!ok(P, x)) continue;
                double cst = cost(P, x);
                if (cst < best.cost) best = {a, b, d, s, x, P, cst};
            }
        }
    }
    if (best.cost == 1e300) { std::fprintf(stderr, "findFine: nothing near %.9g\n", target); std::exit(1); }
    return best;
}

static void putFine(std::uint16_t* k, const Fine& f) { k[0] = f.a; k[1] = f.b; k[2] = f.d; }

int main(int argc, char** argv) {
    if (argc < 3) return 2;
    const std::string name = argv[1], dir = argv[2];
    const unsigned sq = 128;
    std::vector<std::uint16_t> q3(128, 0);
    q3[0] = q3[1] = q3[2] = Hx(1.0);

    if (name == "abs") {
        Inputs in(sq, 2, 1);
        in.setQ(0, std::vector<std::uint16_t>(128, 0));
        for (int e = 0; e < 128; ++e) { in.V(0, 0)[e] = Hx((2 * e + 1) * std::ldexp(1.0, -24)); in.V(0, 1)[e] = 0; }
        in.write(dir, name);
    } else if (name == "floor") {
        // reference key 128 (block 1, visited first, alone): score -r, P = 1; block 0 (no rescale: t = -X >= -8): all 128
        // keys at x = X + log2(1 + 2^-11), P just above (head 0) / below (head 1) the f16 midpoint 2^X*(1+2^-11): the
        // emulated lanes exactly, the hardware lanes 2^-21 (relative) clear of it (checked by the probe). r = X/(2c) splits
        // kappa evenly (kappa = X/2); the reference's share of l is 1/(1 + 2^(X+7)). V col e: every key 1 + (e+1)*2^-10.
        const int X = argc > 3 ? std::stoi(argv[3]) : 1;
        Inputs in(sq, 129, 2);
        const float r = f16Val(H(X / (2 * double(C))));
        const float off = subRN(0.0f, mulRN(C, -r));
        const double mid = std::ldexp(1 + std::ldexp(1.0, -11), X), mg = std::ldexp(1.0, -21);
        // the emulated ex2 errs by up to 9e-5 relative: aim its lanes at the x where it crosses the midpoint
        double lo = X - 1e-2, hi = X + 1e-2;
        for (int it = 0; it < 60; ++it) { double md = (lo + hi) / 2; (double(ex2Emulated(float(md))) < mid ? lo : hi) = md; }
        const double txe = lo, txh = std::log2(mid), tse = (txe - double(off)) / double(C), tsh = (txh - double(off)) / double(C);
        for (unsigned h = 0; h < 2; ++h) {
            in.setQ(h, q3);
            in.K(h, 128)[0] = Hx(-double(r));
            Fine fe = h == 0 ? findFine(tse, off, true, [&](float P, float) { return double(P) > mid; },
                                        [&](float P, float) { return double(P) - mid; })
                             : findFine(tse, off, true, [&](float P, float) { return double(P) < mid; },
                                        [&](float P, float) { return mid - double(P); });
            Fine fh = h == 0 ? findFine(tsh, off, false, [&](float P, float) { return double(P) > mid * (1 + mg); },
                                        [&](float P, float) { return double(P) - mid; })
                             : findFine(tsh, off, false, [&](float P, float) { return double(P) < mid * (1 - mg); },
                                        [&](float P, float) { return mid - double(P); });
            std::printf("floor X=%d r=%.9g head %u: emulated s=%.9g x=%.9g P/mid-1=%.3e; hardware s=%.9g x=%.9g exp2/mid-1=%.3e\n", X, r,
                        h, fe.s, fe.x, double(fe.P) / mid - 1, fh.s, fh.x, double(fh.P) / mid - 1);
            for (int j = 0; j < 128; ++j) putFine(in.K(h, j), emulated(j) ? fe : fh);
            for (int j = 0; j < 129; ++j)
                for (int e = 0; e < 128; ++e) in.V(h, j)[e] = std::uint16_t(0x3C00 + e + 1);
        }
        in.write(dir, name);
    } else if (name == "lfloor") {
        // reference key 128: k = (-16, 0, 0), P = 1; block 0's offset is -RN(c*(-16)) = 16c (no rescale, t = -7.1);
        // block 0's emulated columns at the emulated ex2's largest relative error (x = 7.10055685, the same in both heads),
        // its hardware columns at score -32 (x = -2.04: kappa stays the emulated keys' 5.06); V = 0
        // optional: reference score -r and hardware columns' score shw (defaults 16 and -32, the run's inputs)
        const double r = argc > 3 ? std::stod(argv[3]) : 16.0, shw = argc > 4 ? std::stod(argv[4]) : -32.0;
        Inputs in(sq, 129, 2);
        const float off = subRN(0.0f, mulRN(C, -float(f16Val(Hx(r)))));
        const double tx = 7.10055685, ts = (tx - double(off)) / double(C);
        Fine f = findFine(ts, off, true, [](float, float) { return true; },
                          [](float P, float x) { return -(double(P) / std::exp2(double(x)) - 1); });
        std::printf("lfloor emulated key: s=%.9g x=%.9g P=%.9g (ex2 rel err %.4e)\n", f.s, f.x, f.P, double(f.P) / std::exp2(double(f.x)) - 1);
        for (unsigned h = 0; h < 2; ++h) {
            in.setQ(h, q3);
            in.K(h, 128)[0] = Hx(-r);
            for (int j = 0; j < 128; ++j) {
                if (emulated(j)) putFine(in.K(h, j), f);
                else in.K(h, j)[0] = H(shw);
            }
        }
        in.write(dir, name);
    } else if (name == "len") {
        const unsigned n = argc > 3 ? std::stoul(argv[3]) : 8192;
        Inputs in(sq, n, 4);
        const float off = subRN(0.0f, mulRN(C, 64.0f));  // dominant key score 64, c*64 exact
        // tiny keys: one Fine per (variant, lane kind); every tiny key of a kind is identical
        const double t25 = std::ldexp(1.0, -25), t24 = std::ldexp(1.0, -24);
        Fine A_em = findFine((-25 - double(off)) / C, off, true, [&](float P, float x) { return double(P) <= t25; },
                             [&](float P, float) { return t25 - double(P); });
        // hardware lanes: keep x at least 4e-6 below -25 so the approximate ex2 stays at or below 2^-25
        Fine A_hw = findFine((-25 - double(off)) / C, off, false, [&](float, float x) { return double(x) <= -25 - 4e-6; },
                             [&](float, float x) { return -double(x); });
        double t15 = 1.5 * t24;
        Fine B_em = findFine((std::log2(1.5) - 24 - double(off)) / C, off, true, [&](float P, float) { return double(P) < t15; },
                             [&](float P, float) { return t15 - double(P); });
        Fine B_hw = findFine((std::log2(1.5) - 24 - double(off)) / C, off, false,
                             [&](float, float x) { return double(x) <= std::log2(1.5) - 24 - 4e-6; }, [&](float, float x) { return -double(x); });
        // chain-0-low columns (0, 8, ..., 120: all hardware lanes): P = 2^-24 * (1 + 1/16 + 2^-8): adding it to l in [1, 2) rounds up
        double tc = std::log2(1 + 1.0 / 16 + 1.0 / 256) - 24;
        Fine B_c0 = findFine((tc - double(off)) / C, off, false, [&](float, float x) { return std::fabs(double(x) - tc) < 3e-4; },
                             [&](float, float x) { return std::fabs(double(x) - tc); });
        std::printf("A_em x=%.9g P=%.9g  A_hw x=%.9g  B_em x=%.9g P=%.9g  B_hw x=%.9g  B_c0 x=%.9g\n", A_em.x, A_em.P, A_hw.x,
                    B_em.x, B_em.P, B_hw.x, B_c0.x);
        const double MA = 1.0 + 1023.0 / 1024, MB = 1.0 + 511.0 / 1024;  // tiny keys' V in heads 0 and 1
        for (unsigned h = 0; h < 2; ++h) {
            in.setQ(h, q3);
            const double M = h == 0 ? MA : MB, ulp = std::ldexp(1.0, -10);
            for (unsigned j = 0; j < n; ++j) {
                std::uint16_t* kr = in.K(h, j);
                std::uint16_t* vr = in.V(h, j);
                if (j == n - 1) {
                    kr[0] = Hx(64.0);
                    for (int e = 0; e < 128; ++e) vr[e] = Hx(M - e * ulp);
                    continue;
                }
                int col = j % 128;
                const Fine& f = h == 0 ? (emulated(col) ? A_em : A_hw) : (col % 8 == 0 ? B_c0 : emulated(col) ? B_em : B_hw);
                putFine(kr, f);
                for (int e = 0; e < 128; ++e) vr[e] = Hx(M);
            }
        }
        // head 2 (LSE): reference key n-1 (score 64, P = 1); block B-2's emulated columns but 95 at the emulated ex2's
        // worst fraction (x = 7.1006, 15 keys, l = 1 + 15*137.25 = 2060, just above 2^11, ulp(l) = 2^-12); every other
        // key tiny, sized to the lane it lands in so that each join with l rounds up: chain-0-low columns P = 2^-13(1+e)
        // (half an ulp of l, plus), chain-1-low 2^-17(1+e) (16 of them: half an ulp), chains 2-3 low 2^-18(1+e), high
        // lanes 2^-19(1+e); e = 2^-16.
        {
            const unsigned h = 2, B = (n + 127) / 128;
            in.setQ(h, q3);
            const double eps = std::ldexp(1.0, -16);
            Fine eta = findFine((7.10055685 - double(off)) / C, off, true, [](float, float) { return true; },
                                [](float P, float x) { return -(double(P) / std::exp2(double(x)) - 1); });
            std::map<std::pair<int, bool>, Fine> tiny;  // (exponent, emulated) -> key
            auto tinyKey = [&](int ex, bool em) -> const Fine& {
                auto key = std::make_pair(ex, em);
                auto it = tiny.find(key);
                if (it != tiny.end()) return it->second;
                const double target = std::ldexp(1.0 + eps, ex), tx = std::log2(target);
                Fine f = em ? findFine((tx - double(off)) / C, off, true, [&](float P, float) { return double(P) >= target; },
                                       [&](float P, float) { return double(P) - target; })
                            : findFine((tx - double(off)) / C, off, false, [&](float, float x) { return double(x) >= tx; },
                                       [&](float, float x) { return double(x) - tx; });
                return tiny[key] = f;
            };
            for (unsigned j = 0; j < n; ++j) {
                std::uint16_t* kr = in.K(h, j);
                int col = j % 128;
                if (j == n - 1) { kr[0] = Hx(64.0); continue; }
                if (j / 128 == B - 2 && emulated(col) && col != 95) { putFine(kr, eta); continue; }
                int ex = col % 2 ? -19 : col % 8 == 0 ? -13 : col % 8 == 2 ? -17 : -18;
                putFine(kr, tinyKey(ex, emulated(col)));
            }
            std::printf("head 2: eta x=%.9g P=%.9g (rel err %.4e)", eta.x, eta.P, double(eta.P) / std::exp2(double(eta.x)) - 1);
            for (auto& [k2, f] : tiny) std::printf("  2^%d%s x=%.9g", k2.first, k2.second ? "em" : "hw", f.x);
            std::printf("\n");
        }
        // head 3 (O): every tiny key P just below (k3 + 1/2)*2^-24 (p = k3*2^-24, losing 2^-25; added to l in [1, 2) it
        // rounds up by 2^-25), V = M3 = 1 + j*2^-10 with k3*j = 511 (mod 512): p*M3 = 2*k3*M3 window units (2^-25 while the
        // accumulator is in [1, 2)) has fraction 1022/1024, lost to truncation. In each MMA's 16 keys, r keys carry V = W
        // instead (fraction 1022/1024 or 1023/1024, odd integer part) so the truncated sum is 3 (mod 4) units and the RZ into
        // f32 (ulp 4 units) drops 3 more. k3 = 7: M3 = 1 + 73/1024, W = 1170/2048 (7.998 units -> 7), r = 3 (13*14 + 3*7 = 203);
        // k3 = 1: M3 = 1 + 511/1024, W = 2047/2048 (1.999 -> 1), r = 1 (15*2 + 1 = 31).
        {
            const unsigned h = 3, k3 = argc > 4 ? std::stoul(argv[4]) : 7;
            if (k3 != 7 && k3 != 1) { std::fprintf(stderr, "k3 must be 7 or 1\n"); return 2; }
            const double M3 = k3 == 7 ? 1 + 73.0 / 1024 : 1 + 511.0 / 1024, W = k3 == 7 ? 1170.0 / 2048 : 2047.0 / 2048;
            const unsigned r = k3 == 7 ? 3 : 1;
            in.setQ(h, q3);
            const double tP = (k3 + 0.5) * t24, tx = std::log2(tP);
            // the emulated ex2 errs by up to 9e-5 relative: aim the emulated lanes at the x where it crosses tP
            double lo = tx - 1e-3, hi = tx + 1e-3;
            for (int it = 0; it < 60; ++it) { double mdl = (lo + hi) / 2; (double(ex2Emulated(float(mdl))) < tP ? lo : hi) = mdl; }
            Fine T_em = findFine((lo - double(off)) / C, off, true, [&](float P, float) { return double(P) < tP; },
                                 [&](float P, float) { return tP - double(P); });
            Fine T_hw = findFine((tx - double(off)) / C, off, false, [&](float, float x) { return double(x) <= tx - 4e-6; },
                                 [&](float, float x) { return -double(x); });
            std::printf("head 3: k3=%u M3=%.10g W=%.10g r=%u  T_em x=%.9g P/2^-24=%.9g  T_hw x=%.9g\n", k3, M3, W, r, T_em.x,
                        double(T_em.P) / t24, T_hw.x);
            for (unsigned j = 0; j < n; ++j) {
                std::uint16_t* kr = in.K(h, j);
                std::uint16_t* vr = in.V(h, j);
                if (j == n - 1) {
                    kr[0] = Hx(64.0);
                    for (int e = 0; e < 128; ++e) vr[e] = Hx(M3 - e * std::ldexp(1.0, -10));
                    continue;
                }
                int col = j % 128;
                putFine(kr, emulated(col) ? T_em : T_hw);
                double vv = (col % 16) >= 16 - int(r) ? W : M3;
                for (int e = 0; e < 128; ++e) vr[e] = Hx(vv);
            }
        }
        in.write(dir, name + "-k" + std::to_string(n) + (argc > 4 ? std::string("-p") + argv[4] : std::string()));
    } else if (name == "okappa" || name == "lkappa") {
        // big product 64*64 = 4096 (raw exponent 12, window unit 2^-13); tiny products 2047*2^-24 < 2^-13 (lost);
        // one product per later instruction 2047*2^-22 = 3.998 units (truncated to 3, then the RZ drops the 3)
        const unsigned n = name == "okappa" ? 2 : 1;
        Inputs in(sq, n, 2);
        const double tiny = 2047 * std::ldexp(1.0, -24), three = 2047 * std::ldexp(1.0, -22);
        for (unsigned h = 0; h < 2; ++h) {
            std::vector<std::uint16_t> q(128, Hx(1.0));
            q[0] = Hx(64.0);
            in.setQ(h, q);
            for (unsigned j = 0; j < n; ++j) {
                std::uint16_t* kr = in.K(h, j);
                // okappa: key 0 positive tinies (+RZ), key 1 negative tinies; lkappa: h0 positive score, h1 negative
                bool neg = name == "okappa" ? false : h == 1;
                bool lowerExact = name == "okappa" && j == 1;  // key 1: tinies negative, exact score below the kernel's
                kr[0] = Hx(neg ? -64.0 : 64.0);
                for (int i = 1; i < 128; ++i) {
                    double t = (i % 16 == 15 && !lowerExact) ? three : tiny;
                    if (neg || lowerExact) t = -t;
                    kr[i] = Hx(t);
                }
                std::printf("%s h%u key %u: kernel score %.9g\n", name.c_str(), h, j, score(in.Q(h, 0), kr));
            }
            for (unsigned j = 0; j < n; ++j)
                for (int e = 0; e < 128; ++e) {
                    double M = std::ldexp(1.0 + (e % 32) / 32.0, e / 32 - 1);  // a spread of column scales
                    in.V(h, j)[e] = name == "okappa" ? Hx(j == 0 ? M : -M) : 0;
                }
        }
        in.write(dir, name);
    } else {
        std::fprintf(stderr, "unknown construction %s\n", name.c_str());
        return 2;
    }
    return 0;
}
