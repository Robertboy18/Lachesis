// sim: run fa4sim over a T1552-layout input directory (q.u16, k.u16, v.u16, meta.txt).
//   sim xcheck <dir> <rows> [threads] [approx.tsv]   simulate <rows> rows spread over (batch, head, row), compare with o.u16/lse.u32
//   sim predict <dir> <out> [threads] [approx.tsv]   simulate every row, write <out>/{o.u16,lse.u32,y.f32,meta.txt} and link q, k, v
//   sim inputs <dir> <out.tsv> [threads]             list the approximate instructions' inputs (op, bits), for the probe
#include "fa4sim.hpp"
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstring>
#include <atomic>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <string>
#include <thread>
#include <unistd.h>

using namespace fa4sim;

static std::map<std::string, std::string> readMeta(const std::string& f) {
    std::ifstream in(f);
    if (!in) throw std::runtime_error("cannot read " + f);
    std::map<std::string, std::string> m;
    std::string line;
    while (std::getline(in, line)) {
        auto p = line.find('=');
        if (p != std::string::npos) m[line.substr(0, p)] = line.substr(p + 1);
    }
    return m;
}
template <class T>
static std::vector<T> readArr(const std::string& f, size_t n) {
    std::vector<T> v(n);
    FILE* fp = std::fopen(f.c_str(), "rb");
    if (!fp || std::fread(v.data(), sizeof(T), n, fp) != n) throw std::runtime_error("cannot read " + f);
    std::fclose(fp);
    return v;
}
template <class T>
static void writeArr(const std::string& f, const std::vector<T>& v) {
    FILE* fp = std::fopen(f.c_str(), "wb");
    if (!fp || std::fwrite(v.data(), sizeof(T), v.size(), fp) != v.size()) throw std::runtime_error("cannot write " + f);
    std::fclose(fp);
}
static void readApprox(const std::string& f, Approx& ap) {
    std::ifstream in(f);
    if (!in) throw std::runtime_error("cannot read " + f);
    std::string op, a, b;
    while (in >> op >> a >> b) {
        std::uint32_t x = std::stoul(a, nullptr, 16), y = std::stoul(b, nullptr, 16);
        (op == "ex2" ? ap.ex2 : op == "rcp" ? ap.rcp : ap.lg2)[x] = y;
    }
}

int main(int argc, char** argv) {
    if (argc < 4) { std::fprintf(stderr, "usage: see header\n"); return 2; }
    const std::string mode = argv[1], dir = argv[2];
    auto meta = readMeta(dir + "/meta.txt");
    const unsigned sq = std::stoul(meta["sq"]), sk = std::stoul(meta["sk"]), nh = std::stoul(meta["nh"]),
                   nb = std::stoul(meta["nb"]);
    const float c = F(std::uint32_t(std::stoul(meta.count("scale_bits") ? meta["scale_bits"] : "0x3e0293ee", nullptr, 16)));
    const size_t nQ = size_t(sq) * nh * nb * 128, nKV = size_t(sk) * nh * nb * 128;
    auto q = readArr<std::uint16_t>(dir + "/q.u16", nQ), k = readArr<std::uint16_t>(dir + "/k.u16", nKV),
         v = readArr<std::uint16_t>(dir + "/v.u16", nKV);
    unsigned threads = argc > 4 ? std::stoul(argv[4]) : 16;
    Approx base;
    if (argc > 5) readApprox(argv[5], base);
    if (const char* ex = std::getenv("SIM_APPROX")) readApprox(ex, base);
    auto qrow = [&](unsigned b, unsigned h, unsigned r) { return q.data() + ((size_t(b) * nh + h) * sq + r) * 128; };
    auto kbase = [&](unsigned b, unsigned h) { return k.data() + (size_t(b) * nh + h) * sk * 128; };
    auto vbase = [&](unsigned b, unsigned h) { return v.data() + (size_t(b) * nh + h) * sk * 128; };

    std::vector<std::array<unsigned, 3>> rows;
    const char* sampleEnv = std::getenv("SIM_ROWS");
    if (mode == "xcheck" || (mode == "inputs" && sampleEnv)) {
        unsigned want = mode == "xcheck" ? std::stoul(argv[3]) : std::stoul(sampleEnv);
        size_t total = size_t(sq) * nh * nb;
        for (unsigned i = 0; i < want; ++i) {
            size_t idx = (total * i) / want + (i * 7919) % std::max<size_t>(1, total / want);
            idx %= total;
            rows.push_back({unsigned(idx / (size_t(nh) * sq)), unsigned(idx / sq % nh), unsigned(idx % sq)});
        }
    } else {
        for (unsigned b = 0; b < nb; ++b)
            for (unsigned h = 0; h < nh; ++h)
                for (unsigned r = 0; r < sq; ++r) rows.push_back({b, h, r});
    }
    std::vector<RowOut> res(rows.size());
    // a row whose q equals the previous row's (same batch and head) is the same computation: copy its result
    std::vector<char> dup(rows.size(), 0);
    for (size_t i = 1; i < rows.size(); ++i) {
        auto [b, h, r] = rows[i];
        auto [b0, h0, r0] = rows[i - 1];
        dup[i] = b == b0 && h == h0 && r == r0 + 1 && !std::memcmp(qrow(b, h, r), qrow(b, h, r0), 256);
    }
    std::vector<std::vector<std::uint32_t>> ex2in(threads), rcpin(threads), lg2in(threads);
    std::vector<long> miss(threads, 0);
    std::atomic<size_t> next{0};
    std::vector<std::thread> pool;
    for (unsigned t = 0; t < threads; ++t)
        pool.emplace_back([&, t] {
            Approx ap = base;
            if (mode == "inputs") { ap.logEx2 = &ex2in[t]; ap.logRcp = &rcpin[t]; ap.logLg2 = &lg2in[t]; }
            for (size_t i; (i = next++) < rows.size();) {
                if (dup[i]) continue;
                auto [b, h, r] = rows[i];
                res[i] = simulateRow(qrow(b, h, r), kbase(b, h), vbase(b, h), sk, c, ap);
            }
            miss[t] = ap.missEx2 + ap.missRcp + ap.missLg2;
        });
    for (auto& th : pool) th.join();
    size_t ndup = 0;
    for (size_t i = 1; i < rows.size(); ++i)
        if (dup[i]) { res[i] = res[i - 1]; ++ndup; }
    long misses = 0;
    for (auto m : miss) misses += m;

    if (mode == "inputs") {
        std::set<std::pair<int, std::uint32_t>> s;
        for (unsigned t = 0; t < threads; ++t) {
            for (auto x : ex2in[t]) s.insert({0, x});
            for (auto x : rcpin[t]) s.insert({1, x});
            for (auto x : lg2in[t]) s.insert({2, x});
        }
        std::ofstream o(argv[3]);
        const char* nm[3] = {"ex2", "rcp", "lg2"};
        for (auto& [op, x] : s) { char buf[64]; std::snprintf(buf, 64, "%s %08x\n", nm[op], x); o << buf; }
        std::printf("inputs=%zu\n", s.size());
        return 0;
    }
    if (mode == "xcheck") {
        auto o = readArr<std::uint16_t>(dir + "/o.u16", nQ);
        auto lse = readArr<std::uint32_t>(dir + "/lse.u32", size_t(sq) * nh * nb);
        long same = 0, diff = 0, lsame = 0, ldiff = 0, maxd = 0;
        for (size_t i = 0; i < rows.size(); ++i) {
            auto [b, h, r] = rows[i];
            const std::uint16_t* orow = o.data() + ((size_t(b) * nh + h) * sq + r) * 128;
            int rowdiff = 0;
            for (int e = 0; e < 128; ++e) {
                if (orow[e] == res[i].o[e]) ++same;
                else {
                    ++diff; ++rowdiff;
                    long d = std::labs(long(orow[e]) - long(res[i].o[e]));
                    maxd = std::max(maxd, d);
                    if (diff <= 10)
                        std::printf("o diff b%u h%u r%u e%d: kernel %04x sim %04x (%.9g vs %.9g)\n", b, h, r, e, orow[e],
                                    res[i].o[e], f16Val(orow[e]), f16Val(res[i].o[e]));
                }
            }
            std::uint32_t kl = lse[(size_t(b) * nh + h) * sq + r];
            if (kl == res[i].lse) ++lsame;
            else {
                ++ldiff;
                if (ldiff <= 10)
                    std::printf("lse diff b%u h%u r%u: kernel %08x sim %08x (%.9g vs %.9g) l=%.9g\n", b, h, r, kl, res[i].lse,
                                F(kl), F(res[i].lse), res[i].l);
            }
        }
        std::printf("rows=%zu o_same=%ld o_diff=%ld o_maxdiff_bits=%ld lse_same=%ld lse_diff=%ld approx_model_calls=%ld\n",
                    rows.size(), same, diff, maxd, lsame, ldiff, misses);
        return 0;
    }
    // predict
    const std::string out = argv[3];
    std::vector<std::uint16_t> po(nQ);
    std::vector<float> py(nQ);
    std::vector<std::uint32_t> pl(size_t(sq) * nh * nb);
    int maxResc = 0;
    for (size_t i = 0; i < rows.size(); ++i) {
        auto [b, h, r] = rows[i];
        std::memcpy(po.data() + ((size_t(b) * nh + h) * sq + r) * 128, res[i].o, 256);
        std::memcpy(py.data() + ((size_t(b) * nh + h) * sq + r) * 128, res[i].y, 512);
        pl[(size_t(b) * nh + h) * sq + r] = res[i].lse;
        maxResc = std::max(maxResc, res[i].rescales);
    }
    writeArr(out + "/o.u16", po);
    writeArr(out + "/lse.u32", pl);
    writeArr(out + "/y.f32", py);  // pre-conversion values (not read by check.cpp)
    {
        std::ofstream m(out + "/meta.txt");
        for (auto& [a, b2] : meta) m << a << '=' << b2 << '\n';
        m << "predicted=1\n";
    }
    for (const char* f : {"q.u16", "k.u16", "v.u16"}) {
        std::string src = dir + "/" + f, dst = out + "/" + f;
        if (src != dst) { unlink(dst.c_str()); if (symlink(src.c_str(), dst.c_str())) perror("symlink"); }
    }
    std::printf("predicted rows=%zu (copied %zu with the previous row's q) max_rescales=%d approx_model_calls=%ld\n", rows.size(), ndup,
                maxResc, misses);
    return 0;
}
