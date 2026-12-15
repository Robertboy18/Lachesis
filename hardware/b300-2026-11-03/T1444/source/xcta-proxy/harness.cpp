// HWXCTA1's cross-CTA proxy-fence harness: usage `harness probe.ptx cubin ctas trials launches match`.
// Two-CTA clusters, one CTA per SM: the 200 KiB dynamic window keeps two CTAs off one SM (228 KiB), so a cluster's two
// ranks sit on two SMs; each rank reports its %smid and the row fails if any cluster's ranks share one. `ctas` 0 takes
// every SM, rounded down to even. Each trial rank 0 copies its 192 KiB buffer to a fresh global slice (the host fills
// every slice with ff bytes before each launch) and counts the slice's words: fired (NEW in the exit rows, OLD in the
// entry rows), other (neither; must be 0) and checked. Prints the totals and `same_sm` (must be 0), then per arm (all
// trials, or with `match` 1 the even handoff trials `hand` and the odd delay trials `delay`): trials, fired trials, fired
// words and the window latency's quantiles (c1 - c0, cycles on rank 0's SM clock), then its trials, fired trials and
// fired words per latency bucket (powers of two from 256 cycles; empty buckets omitted), the same edges in every row so
// arms of different rows compare at equal latency; a match row also prints `short_pairs`, the delay trials shorter than
// the preceding handoff trial (must be 0). Exit 1 on other words, same_sm, short pairs or a missing report.
#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>

namespace {
constexpr std::size_t kBytes = 196608;  // the probe's BYTES
constexpr unsigned kDynamic = 200 * 1024;

struct Trial {
    std::uint64_t lat;    // c1 - c0
    std::uint32_t fired;  // fired words
};

template <class T>
T quantile(std::vector<T> v, double q) {
    if (v.empty()) return 0;
    const auto k = std::size_t(q * double(v.size() - 1));
    std::nth_element(v.begin(), v.begin() + k, v.end());
    return v[k];
}

std::vector<std::uint64_t> latencies(const std::vector<Trial>& arm) {
    std::vector<std::uint64_t> v;
    for (const auto& t : arm) v.push_back(t.lat);
    return v;
}

void report(const char* name, const std::vector<Trial>& arm) {
    std::uint64_t words = 0, fired = 0;
    for (const auto& t : arm) {
        words += t.fired;
        fired += t.fired > 0;
    }
    const auto lat = latencies(arm);
    std::printf("arm=%s trials=%zu fired=%llu fired_words=%llu lat_p1=%llu lat_p10=%llu lat_p50=%llu lat_p90=%llu "
                "lat_p99=%llu lat_max=%llu\n", name, arm.size(), (unsigned long long)fired,
                (unsigned long long)words, (unsigned long long)quantile(lat, .01), (unsigned long long)quantile(lat, .1),
                (unsigned long long)quantile(lat, .5), (unsigned long long)quantile(lat, .9),
                (unsigned long long)quantile(lat, .99),
                (unsigned long long)(lat.empty() ? 0 : *std::max_element(lat.begin(), lat.end())));
    constexpr int kBuckets = 10;  // [0,256), [256,512), ..., [65536,inf)
    std::uint64_t n[kBuckets]{}, f[kBuckets]{}, w[kBuckets]{};
    for (const auto& t : arm) {
        int b = 0;
        while (b + 1 < kBuckets && t.lat >= 256ull << b) ++b;
        ++n[b];
        f[b] += t.fired > 0;
        w[b] += t.fired;
    }
    for (int b = 0; b < kBuckets; ++b) {
        if (!n[b]) continue;
        const std::string from = b ? std::to_string(128ull << b) : "0",
                          to = b + 1 < kBuckets ? std::to_string(256ull << b) : "inf";
        std::printf("arm=%s lat=[%s,%s) trials=%llu fired=%llu fired_words=%llu\n", name, from.c_str(), to.c_str(),
                    (unsigned long long)n[b], (unsigned long long)f[b], (unsigned long long)w[b]);
    }
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 7) {
        std::cerr << "usage: harness probe.ptx cubin ctas trials launches match\n";
        return 2;
    }
    const Device gpu;
    int ctas = std::stoi(argv[3]);
    unsigned trials = std::stoul(argv[4]);
    const int launches = std::stoi(argv[5]);
    const bool match = std::stoi(argv[6]);
    if (!ctas) ctas = gpu.sms - gpu.sms % 2;
    if (ctas < 2 || ctas % 2 || trials < 1 || trials > 65536 || launches < 1 || (match && trials < 2)) return 2;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kDynamic));
    int perSm{}, residents{};
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuOccupancyMaxActiveBlocksPerMultiprocessor(&residents, probe, 128, kDynamic));
    std::cout << "shared_per_sm=" << perSm << " dynamic_shared_bytes=" << kDynamic
              << " predicted_ctas_per_sm=" << residents << '\n';
    if (residents != 1) {
        std::cerr << "the window does not hold one CTA per SM\n";
        return 2;
    }

    const std::size_t clusters = ctas / 2, slices = clusters * trials, perWords = 8 * slices;
    CUdeviceptr out{}, dst{}, per{};
    CUDA(cuMemAlloc(&out, 32 * std::size_t(ctas)));
    CUDA(cuMemAlloc(&dst, slices * kBytes));
    CUDA(cuMemAlloc(&per, 4 * perWords));
    void* args[]{&out, &dst, &per, &trials};

    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = 2;
    attr.value.clusterDim.y = 1;
    attr.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = ctas;
    config.gridDimY = config.gridDimZ = 1;
    config.blockDimX = 128;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = kDynamic;
    config.hStream = gpu.stream;
    config.attrs = &attr;
    config.numAttrs = 1;

    std::uint64_t fired = 0, others = 0, checked = 0, runs = 0, sameSm = 0, shortPairs = 0;
    std::vector<std::array<std::uint32_t, 8>> rows(ctas);
    std::vector<std::uint32_t> trialRows(perWords);
    std::vector<Trial> arms[2];  // [0] all trials, or the handoff arm; [1] the delay arm
    for (int launch = 0; launch < launches; ++launch) {
        CUDA(cuMemsetD32Async(dst, 0xffffffff, slices * kBytes / 4, gpu.stream));
        CUDA(cuMemsetD32Async(out, 0xffffffff, 8 * std::size_t(ctas), gpu.stream));
        CUDA(cuMemsetD32Async(per, 0xffffffff, perWords, gpu.stream));
        CUDA(cuLaunchKernelEx(&config, probe, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, 32 * std::size_t(ctas)));
        CUDA(cuMemcpyDtoH(trialRows.data(), per, 4 * perWords));
        for (std::size_t c = 0; c < clusters; ++c) {
            const auto &r0 = rows[2 * c], &r1 = rows[2 * c + 1];
            if (r0[3] != trials || r1[3] != trials || r0[5] != 0 || r1[5] != 1) {
                std::cerr << "cluster " << c << " did not report (or its ranks are not CTAs 2c and 2c+1)\n";
                return 1;
            }
            sameSm += r0[4] == r1[4];
            fired += r0[0];
            others += r0[1];
            checked += r0[2];
            runs += r0[3];
            for (unsigned t = 0; t < trials; ++t) {
                const std::uint32_t* w = &trialRows[8 * (c * trials + t)];
                const auto word = [w](int i) { return w[i] | std::uint64_t(w[i + 1]) << 32; };
                if (w[4] == 0xffffffff || word(0) == ~std::uint64_t{0} || word(2) == ~std::uint64_t{0}) {
                    std::cerr << "cluster " << c << " trial " << t << " did not report\n";
                    return 1;
                }
                const Trial trial{word(2) - word(0), w[4]};
                if (match && t % 2 && trial.lat < arms[0].back().lat) ++shortPairs;  // its pair, trial t - 1
                arms[match && t % 2].push_back(trial);
            }
        }
    }
    std::cout << "fired_words=" << fired << " other=" << others << " checked=" << checked << " trials=" << runs
              << " same_sm=" << sameSm << '\n';
    report(match ? "hand" : "all", arms[0]);
    if (match) {
        report("delay", arms[1]);
        std::printf("short_pairs=%llu\n", (unsigned long long)shortPairs);
    }
    std::fflush(stdout);
    CUDA(cuMemFree(per));
    CUDA(cuMemFree(dst));
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return others || sameSm || shortPairs ? 1 : 0;
}
