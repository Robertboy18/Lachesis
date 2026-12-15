// CARRYDSN1's commit-versus-delay harness: usage `harness probe.ptx cubin ctas trials launches delay cluster match`.
// One CTA per SM: the probe uses 66,596 bytes, but the 120 KiB dynamic window keeps two CTAs off one SM (228 KiB), so a
// cluster's two ranks sit on two SMs and the cross-CTA rows take the DSMEM path. `cluster` is 1, or 2 for the cross-CTA rows. The cold fill W0 reads a 2 GiB buffer of 0xc0 bytes, each trial a fresh 64 KiB slice, and a
// 256 MiB scratch sweep evicts L2 before each launch; the hot fill W1 reads one 64 KiB buffer of 0x5a bytes.
// Prints the W0 words left over W1, other mismatches, words checked, trials, and the hop latency (mean, max cycles, over
// every trial); then, from the per-trial records, per arm (all trials, or with `match` 1 the even hop trials and the odd
// matched delay trials): trials, W0 words, trials with any W0 word (fired), the latency's quantiles, and the slack's (W1's
// issue less the hop thread's FULL return, both on the SM's clock) with the trials at slack <= 0; then the arm's trials,
// fired trials and W0 words per slack stratum: below 0 and above, and in a match row split again at the hop arm's slack
// percentiles 1 and 50. A match row also prints the pairs whose delay fell short of the preceding hop trial's latency
// (must be 0; exit 1 otherwise, as for a mismatch).
#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>

namespace {
struct Trial {
    std::uint32_t lat, w0;  // cycles from W0's issue to W1's; W0 words left
    std::int64_t slack;     // W1's issue less the hop's FULL return, in cycles
};

template <class T>
T quantile(std::vector<T> v, double q) {
    if (v.empty()) return 0;
    const auto k = std::size_t(q * double(v.size() - 1));
    std::nth_element(v.begin(), v.begin() + k, v.end());
    return v[k];
}

std::vector<std::int64_t> slacks(const std::vector<Trial>& arm) {
    std::vector<std::int64_t> v;
    for (const auto& t : arm) v.push_back(t.slack);
    return v;
}

void report(const char* name, const std::vector<Trial>& arm, const std::vector<std::int64_t>& edges, bool timed) {
    std::vector<std::uint32_t> lat;
    std::uint64_t words = 0, fired = 0, early = 0;
    for (const auto& t : arm) {
        lat.push_back(t.lat);
        words += t.w0;
        fired += t.w0 > 0;
        early += t.slack <= 0;
    }
    if (!timed) {  // the cross-CTA rows: rank 0 times neither W1's issue nor anything against the hop
        std::printf("arm=%s trials=%zu w0_left=%llu fired=%llu (no latency or slack)\n", name, arm.size(),
                    (unsigned long long)words, (unsigned long long)fired);
        return;
    }
    const auto slack = slacks(arm);
    std::printf("arm=%s trials=%zu w0_left=%llu fired=%llu lat_p1=%u lat_p10=%u lat_p50=%u lat_p90=%u lat_p99=%u "
                "lat_max=%u slack_min=%lld slack_p1=%lld slack_p50=%lld slack_p99=%lld slack_le0=%llu\n", name,
                arm.size(), (unsigned long long)words, (unsigned long long)fired, quantile(lat, .01),
                quantile(lat, .1), quantile(lat, .5), quantile(lat, .9), quantile(lat, .99),
                lat.empty() ? 0 : *std::max_element(lat.begin(), lat.end()),
                slack.empty() ? 0LL : (long long)*std::min_element(slack.begin(), slack.end()),
                (long long)quantile(slack, .01), (long long)quantile(slack, .5), (long long)quantile(slack, .99),
                (unsigned long long)early);
    for (std::size_t e = 0; e <= edges.size(); ++e) {
        const bool first = e == 0, last = e == edges.size();
        const std::int64_t lo = first ? INT64_MIN : edges[e - 1], hi = last ? INT64_MAX : edges[e];
        std::uint64_t n = 0, f = 0, w = 0;
        for (const auto& t : arm) {
            if (t.slack < lo || t.slack >= hi) continue;
            ++n;
            f += t.w0 > 0;
            w += t.w0;
        }
        const std::string from = first ? "-inf" : std::to_string(lo), to = last ? "inf" : std::to_string(hi);
        std::printf("arm=%s slack=[%s,%s) trials=%llu fired=%llu w0_left=%llu\n", name, from.c_str(), to.c_str(),
                    (unsigned long long)n, (unsigned long long)f, (unsigned long long)w);
    }
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 9) {
        std::cerr << "usage: harness probe.ptx cubin ctas trials launches delay cluster match\n";
        return 2;
    }
    const Device gpu;
    int ctas = std::stoi(argv[3]);
    unsigned trials = std::stoul(argv[4]);
    const int launches = std::stoi(argv[5]);
    unsigned delay = std::stoul(argv[6]);
    const unsigned cluster = std::stoul(argv[7]);
    const bool match = std::stoi(argv[8]);
    if (!ctas) ctas = gpu.sms - gpu.sms % cluster;
    if (ctas < 1 || ctas % cluster || trials < 1 || launches < 1 || (match && trials < 2)) return 2;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    const unsigned dynamicBytes = 120 * 1024;
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamicBytes));
    if (cluster > 1) CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_NON_PORTABLE_CLUSTER_SIZE_ALLOWED, 0));

    const std::size_t src0Bytes = std::size_t{2} << 30, scratchBytes = std::size_t{256} << 20;
    CUdeviceptr out{}, src0{}, src1{}, scratch{}, per{};
    const std::size_t perWords = 8 * std::size_t(ctas) * trials;
    CUDA(cuMemAlloc(&out, 32 * std::size_t(ctas)));
    CUDA(cuMemAlloc(&per, 4 * perWords));
    CUDA(cuMemAlloc(&src0, src0Bytes));
    CUDA(cuMemAlloc(&src1, 65536));
    CUDA(cuMemAlloc(&scratch, scratchBytes));
    CUDA(cuMemsetD8(src0, 0xc0, src0Bytes));
    CUDA(cuMemsetD8(src1, 0x5a, 65536));
    std::uint64_t bytes0 = src0Bytes;
    void* args[]{&out, &src0, &src1, &bytes0, &trials, &delay, &per};

    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = cluster;
    attr.value.clusterDim.y = 1;
    attr.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = ctas;
    config.gridDimY = config.gridDimZ = 1;
    config.blockDimX = 128;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = dynamicBytes;
    config.hStream = gpu.stream;
    config.attrs = &attr;
    config.numAttrs = 1;

    std::uint64_t survivors = 0, others = 0, checked = 0, runs = 0, latSum = 0, latMax = 0;
    std::vector<std::array<std::uint32_t, 8>> rows(ctas);
    std::vector<std::uint32_t> trialRows(perWords);
    std::vector<Trial> arms[2];  // [0] all trials, or the hop arm; [1] the matched delay arm
    std::uint64_t shortPairs = 0;
    for (int launch = 0; launch < launches; ++launch) {
        CUDA(cuMemsetD32Async(scratch, launch, scratchBytes / 4, gpu.stream));
        CUDA(cuMemsetD32Async(out, 0xffffffff, 8 * std::size_t(ctas), gpu.stream));
        CUDA(cuMemsetD32Async(per, 0xffffffff, perWords, gpu.stream));
        CUDA(cuLaunchKernelEx(&config, probe, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, 32 * std::size_t(ctas)));
        CUDA(cuMemcpyDtoH(trialRows.data(), per, 4 * perWords));
        for (int c = 0; c < ctas; ++c) {
            const auto& r = rows[c];
            if (cluster > 1 && c % cluster) continue;  // rank 1 counts nothing
            if (r[3] != trials) {
                std::cerr << "cta " << c << " did not report\n";
                return 1;
            }
            survivors += r[0];
            others += r[1];
            checked += r[2];
            runs += r[3];
            latSum += r[4] | std::uint64_t(r[5]) << 32;
            latMax = std::max<std::uint64_t>(latMax, r[6]);
            for (unsigned t = 0; t < trials; ++t) {
                const std::uint32_t* w = &trialRows[8 * (std::size_t(c) * trials + t)];
                const auto word = [w](int i) { return w[i] | std::uint64_t(w[i + 1]) << 32; };
                if (w[6] == 0xffffffff || word(4) == ~std::uint64_t{0}) {
                    std::cerr << "cta " << c << " trial " << t << " did not report\n";
                    return 1;
                }
                const Trial trial{std::uint32_t(word(2) - word(0)), w[6], std::int64_t(word(2) - word(4))};
                if (match && t % 2 && trial.lat < arms[0].back().lat) ++shortPairs;  // its pair, trial t - 1
                arms[match && t % 2].push_back(trial);
            }
        }
    }
    std::cout << "w0_left=" << survivors << " other=" << others << " checked=" << checked << " trials=" << runs
              << " hop_mean=" << (runs ? latSum / runs : 0) << " hop_max=" << latMax << '\n';
    // Slack strata: below 0 (W1 issued before the hop saw FULL), and in a match row also the hop arm's own slack
    // percentiles 1 and 50, so the delay arm's trials issued as late after FULL as the hop's own are counted apart.
    std::vector<std::int64_t> edges{0};
    if (match) {
        const auto hop = slacks(arms[0]);
        for (double q : {.01, .5})
            if (quantile(hop, q) > edges.back()) edges.push_back(quantile(hop, q));
    }
    report(match ? "hop" : "all", arms[0], edges, cluster == 1);
    if (match) {
        report("delay", arms[1], edges, true);
        std::printf("short_pairs=%llu\n", (unsigned long long)shortPairs);
    }
    std::fflush(stdout);
    return others || shortPairs ? 1 : 0;
}
