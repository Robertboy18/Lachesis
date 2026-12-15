// HWCTA2 cta2-pair harness. Read README.md first.
// usage: harness probe.(ptx|cubin) jit.cubin part seconds n
//   part 1 (pair-mma) and 3 (commit-refill): two-CTA clusters, one CTA per SM (a 120 KiB window), every SM (an even
//     count); n rounds (1) or trials (3) per launch. Part 3's source holds 16 KiB of bf16 1.0, then 16 KiB of 2.0.
//   part 2 (dealloc): two CTAs per SM (a 96 KiB window), 2 x SMs CTAs, so co-resident pairs queue on the 512 columns.
//     n = 1 (HOLDER rows): one pair CTA per SM (120 KiB) and, on a second stream, the cubin's `holder` kernel, one
//     single-CTA 512-column holder per SM (80 KiB), which allocates once every pair CTA has (the flag word);
//     sm_mismatch counts SMs per launch not showing exactly one pair CTA and one holder. Both kernels take `live`, a
//     per-SM word array zeroed each launch: a pair CTA's thread adds 1 at entry and takes it back when the whole CTA is
//     done; a holder stores the word it read right after its grant (word 5 >> 8): holder_beside counts holders granted
//     while a pair CTA was live on their SM, live_left the words not back at 0 after a launch. In holder rows each
//     holder counts itself on hstart (flag word 1) at entry and each pair CTA holds its users until hstart reaches the
//     holder count (at most 0.5 s; a timeout is word 5 >> 8, counted as pair_hold_timeouts). Both kernels prefer the
//     largest shared memory carveout (CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT 100, HWCTA4), so an SM
//     configured for a pair CTA has room for a holder beside it.
// The window sets residency; the harness refuses a footprint c (dynamic plus static shared, rounded to 128 bytes, plus
// the driver's reserved bytes) outside 2c > per-SM shared (parts 1, 3) or 2c <= per-SM shared < 3c (part 2; with
// holders, of footprint h: 2c > per-SM shared, c + h <= per-SM shared < c + 2h), since
// the occupancy API reports 1 for any tcgen05.alloc kernel (T053). Part 2 also refuses unless registers fit: a CTA's
// are its warps x (regs x 32 rounded up to 256), and two pair CTAs (a pair CTA and a holder, with holders) must not
// exceed the per-SM registers (T1447's 12.9.86 kernel, at 253 registers, fitted one). Launches until `seconds` have passed, printing
// running totals every 10 s. Exit 1 if a CTA did not report, its rank is not its CTA id's parity, two ranks of a
// cluster share an SM (parts 1, 3), or a CUDA call fails (check() prints which).
#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <map>
#include <string>

namespace {
constexpr unsigned kLogN = 64;  // the probe's LOGN
constexpr unsigned kRegion = 16384;  // part 3's REGION
constexpr unsigned kLiveN = 1024;  // part 2's `live` words, indexed by %smid
using Row = std::array<std::uint32_t, 16>;

std::uint64_t u64(const Row& r, int w) { return r[w] | std::uint64_t(r[w + 1]) << 32; }

template <class T>
T quantile(std::vector<T> v, double q) {
    if (v.empty()) return 0;
    const auto k = std::size_t(q * double(v.size() - 1));
    std::nth_element(v.begin(), v.begin() + k, v.end());
    return v[k];
}

template <class T>
void quantiles(const char* name, const std::vector<T>& v) {
    std::printf("%s n=%zu p0=%lld p1=%lld p50=%lld p99=%lld p100=%lld\n", name, v.size(),
                (long long)quantile(v, 0), (long long)quantile(v, .01), (long long)quantile(v, .5),
                (long long)quantile(v, .99), (long long)quantile(v, 1));
}

// Part 1: a logged chunk's first value (round t, rank r, TMEM lane l) against Y_t + 4080 s_t m, m = (2l + 1) << r.
// Returns the class and, for stale A chunks, the stale-chunk mask (bit c: chunk c held round t - 1's value).
std::string decode(std::uint32_t t, std::uint32_t tag, std::uint32_t bits, unsigned& mask) {
    mask = 0;
    const unsigned rank = tag >> 8 & 1, lane = tag & 0xff;
    float f;
    std::memcpy(&f, &bits, 4);
    if (!std::isfinite(f)) return "other";
    const bool odd = t & 1;
    const double yt = odd ? 8388608.0 : 4194304.0, yobs = f > 6291456.0 ? 8388608.0 : 4194304.0;
    std::string c = yobs != yt ? "y_stale" : "";
    const double qd = (double(f) - yobs) / 16.0;
    if (qd != std::floor(qd)) return c + (c.empty() ? "" : ",") + "a_other";
    const long long q = (long long)qd;
    if (q == 0) return c + (c.empty() ? "" : ",") + "a_zero";
    const int v2 = __builtin_ctzll((unsigned long long)std::llabs(q));
    if (v2 > 1) return c + (c.empty() ? "" : ",") + "a_other";
    const unsigned src = v2;  // the A source's rank: m is odd in rank 0, twice odd in rank 1
    if (src != rank) c += std::string(c.empty() ? "" : ",") + "a_peer";
    const long long msrc = (2ll * lane + 1) << src;
    if (q % msrc) return c + (c.empty() ? "" : ",") + "a_other_lane";
    const long long u = q / msrc * (odd ? -1 : 1);  // sum over new chunks of 2^c minus sum over stale chunks
    if (u > 255 || u < -255 || (255 - u) % 2) return c + (c.empty() ? "" : ",") + "a_other";
    mask = unsigned((255 - u) / 2);
    if (mask) c += std::string(c.empty() ? "" : ",") + "a_stale";
    return c.empty() ? "unexplained" : c;
}

struct Geometry {
    unsigned threads, dynamic, ctasPerSm;
};

// A CTA's registers: each warp's allocation is regs x 32 rounded up to 256.
long ctaRegs(int regs, unsigned threads) { return long(threads + 31) / 32 * ((long(regs) * 32 + 255) / 256 * 256); }
}  // namespace

int main(int argc, char** argv) {
    if (argc != 6) {
        std::cerr << "usage: harness probe.(ptx|cubin) jit.cubin part seconds n\n";
        return 2;
    }
    const int part = std::stoi(argv[3]), seconds = std::stoi(argv[4]);
    const unsigned n = std::stoul(argv[5]);
    if (part < 1 || part > 3 || seconds < 1 || (part != 2 && (n < 1 || n > 1u << 20)) || (part == 2 && n > 1)) return 2;
    const bool holders = part == 2 && n == 1;
    const Geometry geo = part == 1 ? Geometry{288, 120 * 1024, 1}
                       : part == 2 ? (holders ? Geometry{160, 120 * 1024, 1} : Geometry{160, 96 * 1024, 2})
                                   : Geometry{256, 120 * 1024, 1};
    constexpr unsigned kHolderDynamic = 80 * 1024, kHolderThreads = 128;
    const Device gpu;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, geo.dynamic));
    int perSm{}, reserved{}, statics{}, regs{}, regsPerSm{};
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
    CUDA(cuFuncGetAttribute(&statics, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
    CUDA(cuFuncGetAttribute(&regs, CU_FUNC_ATTRIBUTE_NUM_REGS, probe));
    CUDA(cuDeviceGetAttribute(&regsPerSm, CU_DEVICE_ATTRIBUTE_MAX_REGISTERS_PER_MULTIPROCESSOR, gpu.dev));
    const long c = (long(geo.dynamic) + statics + 127) / 128 * 128 + reserved;
    const long cRegs = ctaRegs(regs, geo.threads);
    bool fits = geo.ctasPerSm == 1 ? 2 * c > perSm : 2 * c <= perSm && perSm < 3 * c;
    bool regsFit = part != 2 || (!holders && 2 * cRegs <= regsPerSm);
    CUfunction holder{};
    int hStatics{}, hRegs{};
    if (holders) {
        CUDA(cuModuleGetFunction(&holder, module, "holder"));
        CUDA(cuFuncSetAttribute(holder, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kHolderDynamic));
        CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100));
        CUDA(cuFuncSetAttribute(holder, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100));
        CUDA(cuFuncGetAttribute(&hStatics, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, holder));
        CUDA(cuFuncGetAttribute(&hRegs, CU_FUNC_ATTRIBUTE_NUM_REGS, holder));
    }
    const long h = (long(kHolderDynamic) + hStatics + 127) / 128 * 128 + reserved;
    const long hCtaRegs = holders ? ctaRegs(hRegs, kHolderThreads) : 0;
    std::printf("geometry part=%d threads=%u dynamic=%u static=%d reserved=%d footprint=%ld per_sm=%d ctas_per_sm=%u "
                "regs=%d cta_regs=%ld regs_per_sm=%d", part, geo.threads, geo.dynamic, statics, reserved, c, perSm,
                geo.ctasPerSm, regs, cRegs, regsPerSm);
    if (holders) {
        fits = fits && c + h <= perSm && perSm < c + 2 * h;
        regsFit = cRegs + hCtaRegs <= regsPerSm;
        std::printf(" holder_regs=%d holder_cta_regs=%ld", hRegs, hCtaRegs);
    }
    std::printf("\n");
    if (holders) std::printf("holders dynamic=%u footprint=%ld carveout=100\n", kHolderDynamic, h);
    if (!regsFit) {
        std::cerr << "the registers do not give " << (holders ? "a pair CTA and a holder" : "two pair CTAs")
                  << " per SM\n";
        return 2;
    }
    if (!fits) {
        std::cerr << "the window does not give " << geo.ctasPerSm << " CTA(s) per SM\n";
        return 2;
    }
    const int ctas = geo.ctasPerSm * gpu.sms - geo.ctasPerSm * gpu.sms % 2;
    CUdeviceptr out{}, log{}, src{}, hout{}, flag{}, live{};
    CUDA(cuMemAlloc(&out, 64 * std::size_t(ctas)));
    CUDA(cuMemAlloc(&hout, 64 * std::size_t(gpu.sms)));
    CUDA(cuMemAlloc(&flag, 8));  // word 0: pair CTAs that allocated; word 1 (hstart): holders started
    CUDA(cuMemAlloc(&live, 4 * std::size_t(kLiveN)));
    CUDA(cuMemAlloc(&log, 16 * kLogN * std::size_t(ctas)));
    CUDA(cuMemAlloc(&src, 2 * kRegion));
    CUDA(cuMemsetD16(src, 0x3f80, kRegion / 2));
    CUDA(cuMemsetD16(src + kRegion, 0x4000, kRegion / 2));
    unsigned nn = n, expect = ctas, hcount = gpu.sms;
    void* args1[]{&out, &log, &nn};
    void* args2[]{&out, &flag, &live, &hcount};
    void* argsH[]{&hout, &flag, &expect, &live};
    CUstream stream2{};
    CUevent done2{};
    CUDA(cuStreamCreate(&stream2, CU_STREAM_NON_BLOCKING));
    CUDA(cuEventCreate(&done2, CU_EVENT_DISABLE_TIMING));
    void* args3[]{&out, &log, &src, &nn};
    void** args = part == 1 ? args1 : part == 2 ? args2 : args3;

    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = 2;
    attr.value.clusterDim.y = 1;
    attr.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = ctas;
    config.gridDimY = config.gridDimZ = 1;
    config.blockDimX = geo.threads;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = geo.dynamic;
    config.hStream = gpu.stream;
    config.attrs = &attr;
    config.numAttrs = 1;
    std::printf("ctas=%d clusters=%d n=%u seconds=%d\n", ctas, ctas / 2, n, seconds);

    std::vector<Row> rows(ctas);
    std::vector<std::array<std::uint32_t, 4>> logs(std::size_t(ctas) * kLogN);
    // parts 1 and 3, per rank: cells checked, wrong, wrong Y (part 1); log classes and values
    std::uint64_t cells[2]{}, wrong[2]{}, wrongY[2]{}, sameSm = 0, launches = 0, units = 0;
    std::map<std::string, std::uint64_t> classes[2], classCells[2];
    std::map<unsigned, std::uint64_t> masks[2];
    std::map<std::uint32_t, std::uint64_t> values[2];
    // part 2
    std::uint64_t foreign[2]{}, checked[2]{}, overlaps = 0, queued = 0, earlyAfter = 0, pairs = 0, undone = 0;
    std::uint64_t hForeign = 0, hChecked = 0, hTimeouts = 0, hRows = 0, smMismatch = 0, hBeside = 0, liveLeft = 0, holdTimeouts = 0;
    std::vector<std::uint32_t> liveWords(kLiveN);
    std::vector<Row> hrows(gpu.sms);
    std::vector<long long> overlapNs, waitNs, deallocNs[2], earlyLead;
    const auto start = std::chrono::steady_clock::now();
    auto lastPrint = start;
    const auto print = [&](const char* what) {
        if (part == 2) {
            std::printf("%s launches=%llu pairs=%llu foreign_rank0=%llu foreign_rank1=%llu checked=%llu overlaps=%llu "
                        "queued=%llu early_ret_after_late_issue=%llu undone=%llu same_sm=%llu\n", what,
                        (unsigned long long)launches, (unsigned long long)pairs, (unsigned long long)foreign[0],
                        (unsigned long long)foreign[1], (unsigned long long)(checked[0] + checked[1]),
                        (unsigned long long)overlaps, (unsigned long long)queued, (unsigned long long)earlyAfter,
                        (unsigned long long)undone, (unsigned long long)sameSm);
            if (holders)
                std::printf("%s holders=%llu holder_beside=%llu holder_foreign=%llu holder_checked=%llu "
                            "holder_timeouts=%llu pair_hold_timeouts=%llu sm_mismatch=%llu live_left=%llu\n", what, (unsigned long long)hRows,
                            (unsigned long long)hBeside, (unsigned long long)hForeign, (unsigned long long)hChecked,
                            (unsigned long long)hTimeouts, (unsigned long long)holdTimeouts,
                            (unsigned long long)smMismatch,
                            (unsigned long long)liveLeft);
        } else {
            for (int r = 0; r < 2; ++r)
                std::printf("%s rank=%d launches=%llu units=%llu cells=%llu wrong=%llu wrong_y=%llu wrong_a=%llu\n", what,
                            r, (unsigned long long)launches, (unsigned long long)units, (unsigned long long)cells[r],
                            (unsigned long long)wrong[r], (unsigned long long)wrongY[r],
                            (unsigned long long)(wrong[r] - wrongY[r]));
        }
        std::fflush(stdout);
    };
    while (std::chrono::steady_clock::now() - start < std::chrono::seconds(seconds)) {
        CUDA(cuMemsetD32Async(out, 0, 16 * std::size_t(ctas), gpu.stream));
        CUDA(cuMemsetD32Async(log, 0, 4 * kLogN * std::size_t(ctas), gpu.stream));
        CUDA(cuMemsetD32Async(hout, 0, 16 * std::size_t(gpu.sms), gpu.stream));
        CUDA(cuMemsetD32Async(flag, 0, 2, gpu.stream));
        CUDA(cuMemsetD32Async(live, 0, kLiveN, gpu.stream));
        if (holders) {  // the second stream waits for the memsets only, so the two kernels run side by side
            CUDA(cuEventRecord(done2, gpu.stream));
            CUDA(cuStreamWaitEvent(stream2, done2, 0));
        }
        CUDA(cuLaunchKernelEx(&config, probe, args, nullptr));
        if (holders) {  // the pairs first, then the holders beside them; the host waits for both
            CUDA(cuLaunchKernel(holder, gpu.sms, 1, 1, kHolderThreads, 1, 1, kHolderDynamic, stream2, argsH, nullptr));
            CUDA(cuEventRecord(done2, stream2));
            CUDA(cuStreamWaitEvent(gpu.stream, done2, 0));
        }
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, 64 * std::size_t(ctas)));
        if (holders) CUDA(cuMemcpyDtoH(hrows.data(), hout, 64 * std::size_t(gpu.sms)));
        if (part == 2) {  // every pair CTA took its count back, so every word is 0 again
            CUDA(cuMemcpyDtoH(liveWords.data(), live, 4 * std::size_t(kLiveN)));
            liveLeft += std::count_if(liveWords.begin(), liveWords.end(), [](std::uint32_t v) { return v != 0; });
        }
        ++launches;
        if (part != 2) {
            CUDA(cuMemcpyDtoH(logs.data(), log, 16 * kLogN * std::size_t(ctas)));
            const int wRounds = part == 1 ? 3 : 2, wSm = wRounds + 1, wRank = wRounds + 2, wLog = wRounds + 3;
            for (int k = 0; k < ctas; ++k) {
                const Row& r = rows[k];
                if (r[wRounds] != n || r[wRank] != unsigned(k & 1)) {
                    std::cerr << "CTA " << k << " did not report, or its rank is not " << (k & 1) << '\n';
                    return 1;
                }
                if (k & 1) sameSm += r[wSm] == rows[k - 1][wSm];
                const int rk = k & 1;
                cells[rk] += r[0];
                wrong[rk] += r[1];
                if (part == 1) wrongY[rk] += r[2];
                units += rk == 0 ? n : 0;
                for (unsigned i = 0; i < std::min(r[wLog], kLogN); ++i) {
                    const auto& e = logs[std::size_t(k) * kLogN + i];
                    if (part == 1) {
                        unsigned m = 0;
                        const std::string cls = decode(e[0], e[1], e[3], m);
                        ++classes[rk][cls];
                        classCells[rk][cls] += e[2];
                        if (m) ++masks[rk][m];
                    } else {
                        ++values[rk][e[3]];
                    }
                }
            }
        } else {
            // Per SM, the CTAs' TMEM use intervals [first, last] by start: an overlap is a later holder writing
            // before an earlier one's last read; queued counts later holders whose alloc was issued before that read.
            std::map<std::uint32_t, std::vector<int>> bySm;
            for (int k = 0; k < ctas; ++k) {
                const Row& r = rows[k];
                if (r[2] == 0 || r[4] != unsigned(k & 1)) {
                    std::cerr << "CTA " << k << " did not report, or its rank is not " << (k & 1) << '\n';
                    return 1;
                }
                if (r[3] >= kLiveN) {
                    std::cerr << "CTA " << k << " ran on SM " << r[3] << ", beyond the live array\n";
                    return 1;
                }
                undone += (r[5] & 0xff) != 1;
                holdTimeouts += r[5] >> 8 != 0;  // a pair CTA's wait for the holders timed out (holder rows)
                foreign[k & 1] += r[0];
                checked[k & 1] += r[1];
                bySm[r[3]].push_back(k);
            }
            // holder rows join the per-SM intervals as indices ctas + j
            for (int j = 0; holders && j < gpu.sms; ++j) {
                const Row& r = hrows[j];
                if (r[2] == 0 || (r[4] != 2 && r[4] != 3) || (r[5] & 0xff) != 1) {
                    std::cerr << "holder " << j << " did not report\n";
                    return 1;
                }
                ++hRows;
                hTimeouts += r[4] == 3;
                hBeside += r[5] >> 8 != 0;  // a pair CTA was live on the holder's SM when it was granted
                hForeign += r[0];
                hChecked += r[1];
                bySm[r[3]].push_back(ctas + j);
            }
            const auto row = [&](int k) -> const Row& { return k < ctas ? rows[k] : hrows[k - ctas]; };
            for (auto& [sm, ks] : bySm) {
                // with holders every SM must show one pair CTA and one holder, else the geometry is not as built
                const auto nh = std::count_if(ks.begin(), ks.end(), [&](int k) { return k >= ctas; });
                if (holders && (nh != 1 || ks.size() != 2)) ++smMismatch;
                std::sort(ks.begin(), ks.end(), [&](int a, int b) { return u64(row(a), 8) < u64(row(b), 8); });
                for (std::size_t i = 1; i < ks.size(); ++i) {
                    const Row &a = row(ks[i - 1]), &b = row(ks[i]);
                    if (u64(b, 8) < u64(a, 10)) {
                        ++overlaps;
                        overlapNs.push_back((long long)(u64(a, 10) - u64(b, 8)));
                    } else if (u64(b, 6) < u64(a, 10)) {
                        ++queued;
                        waitNs.push_back((long long)(u64(b, 8) - u64(b, 6)));
                    }
                }
            }
            for (int k = 0; k + 1 < ctas; k += 2) {
                const Row &r0 = rows[k], &r1 = rows[k + 1];
                ++pairs;
                sameSm += r0[3] == r1[3];
                deallocNs[0].push_back((long long)(u64(r0, 14) - u64(r0, 12)));
                deallocNs[1].push_back((long long)(u64(r1, 14) - u64(r1, 12)));
                // the rank whose dealloc issued first (in d_early*, d_mma the early one): did it return only after
                // its peer issued its own (blocked for the peer), and by how much did it lead the peer's issue?
                const bool zeroFirst = u64(r0, 12) <= u64(r1, 12);
                const Row &e = zeroFirst ? r0 : r1, &l = zeroFirst ? r1 : r0;
                earlyAfter += u64(e, 14) > u64(l, 12);
                earlyLead.push_back((long long)(u64(l, 12) - u64(e, 14)));
            }
        }
        if (std::chrono::steady_clock::now() - lastPrint > std::chrono::seconds(10)) {
            lastPrint = std::chrono::steady_clock::now();
            print("progress");
        }
    }
    print("total");
    if (part == 2) {
        quantiles("overlap_ns", overlapNs);
        quantiles("queued_wait_ns", waitNs);
        quantiles("dealloc_ns_rank0", deallocNs[0]);
        quantiles("dealloc_ns_rank1", deallocNs[1]);
        quantiles("early_ret_before_late_issue_ns", earlyLead);
    } else {
        std::printf("same_sm=%llu\n", (unsigned long long)sameSm);
        for (int r = 0; r < 2; ++r) {
            for (const auto& [cls, k] : classes[r])
                std::printf("log rank=%d class=%s chunks=%llu cells=%llu\n", r, cls.c_str(), (unsigned long long)k,
                            (unsigned long long)classCells[r][cls]);
            std::vector<std::pair<std::uint64_t, unsigned>> top;
            for (const auto& [m, k] : masks[r]) top.push_back({k, m});
            std::sort(top.rbegin(), top.rend());
            for (std::size_t i = 0; i < std::min<std::size_t>(top.size(), 8); ++i)
                std::printf("log rank=%d stale_mask=0x%02x chunks=%llu\n", r, top[i].second,
                            (unsigned long long)top[i].first);
            std::vector<std::pair<std::uint64_t, std::uint32_t>> vals;
            for (const auto& [v, k] : values[r]) vals.push_back({k, v});
            std::sort(vals.rbegin(), vals.rend());
            for (std::size_t i = 0; i < std::min<std::size_t>(vals.size(), 8); ++i) {
                float f;
                std::memcpy(&f, &vals[i].second, 4);
                std::printf("log rank=%d value=%g chunks=%llu\n", r, f, (unsigned long long)vals[i].first);
            }
        }
    }
    std::fflush(stdout);
    CUDA(cuEventDestroy(done2));
    CUDA(cuStreamDestroy(stream2));
    CUDA(cuMemFree(live));
    CUDA(cuMemFree(flag));
    CUDA(cuMemFree(hout));
    CUDA(cuMemFree(src));
    CUDA(cuMemFree(log));
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return part != 2 && sameSm ? 1 : 0;
}
