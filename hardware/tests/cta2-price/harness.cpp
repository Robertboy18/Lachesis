// HWCTA3 cta2-price harness. Read README.md first.
// usage: harness shape rounds timing.csv checks.txt B=b.cubin NAME=arm.cubin ...
//   shape f4k (SHAPE 1, seqlen 4096, 32 heads), f8k (SHAPE 1, seqlen 8192, 16 heads) or g (SHAPE 2, 8192^3); the first
//   arm is B, the kernel as written. Two arms are added from B's cubin: R, B loaded again as its own module (the A/A
//   control), and CAL, B with a tail spin of 1% of B's launch time (the calibration). Each arm launches with its
//   module's `probe_threads` (the shape's threads, or 32 more with the probe's added relay warp, RWARP).
// Before timing, every arm runs once and is checked (checks.txt, one line per arm): every cluster that ran reports both
// ranks on two SMs; the tiles it took (its own, then the scheduler's responses) cover every tile exactly once over the
// clusters that ran; every role in both CTAs read the scheduler's responses in order (the same values); the producers'
// fills and the tiles drained and issued match the tiles taken; and rank 0's FULL[0] address as each CTA's producer
// formed it (E-mapa's row) is printed per rank; with the added warp, its responses (role 7) match too and its FULL
// waits (out word 15 of the even CTA) number every fill. The same checks run again after timing.
// Timing (hwprice4's order, from EPRICE1): a sample is CUDA-event time per launch over a CUDA graph of the shape's
// launches; a round times every other arm once beside its own B batch, the arms rotating by one place every two rounds
// and taken in pairs, X B B Y on even rounds and Y B B X on odd ones (an odd arm out X B, then B X). At least a second
// of untimed rounds first, then `rounds` rounds into timing.csv (per arm: its B's microseconds, then its own).
// Exit 1 on a CUDA error or a bad launch geometry, 4 if an arm fails a check.
#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <map>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {

struct Shape {
    std::string name;
    int kernel;  // SHAPE: 1 fa4-clc-causal-2cta, 2 the GEMM
    unsigned nq, heads, threads, dynamic, launches;
    unsigned tiles() const { return kernel == 1 ? nq * heads : 512; }
};

Shape shapeOf(const std::string& name) {
    if (name == "f4k") return {name, 1, 8, 32, 512, 232448, 16};
    if (name == "f8k") return {name, 1, 16, 16, 512, 232448, 8};
    if (name == "g") return {name, 2, 0, 0, 384, 230400, 4};
    throw std::runtime_error("shape is f4k, f8k or g");
}

std::uint32_t mix(std::uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdull;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ull;
    x ^= x >> 33;
    return static_cast<std::uint32_t>(x);
}

// 16-bit words of magnitude in [0.5, 1) and either sign: bf16 (exponent 0x3f) or f16 (0x38 | 0x3b), finite, so the
// tensor cores see varied operand bits as the kernels' data gives them
CUdeviceptr input(std::size_t halves, bool bf16, std::uint64_t seed) {
    std::vector<std::uint16_t> host(halves);
    for (std::size_t i = 0; i < halves; ++i) {
        const std::uint32_t m = mix(seed * 0x9e3779b97f4a7c15ull + i);
        host[i] = bf16 ? std::uint16_t((m & 0x807f) | 0x3f00) : std::uint16_t((m & 0x83ff) | 0x3800);
    }
    CUdeviceptr p{};
    CUDA(cuMemAlloc(&p, halves * 2));
    CUDA(cuMemcpyHtoD(p, host.data(), halves * 2));
    return p;
}

// a row-major rows x cols 16-bit tensor, box (box_cols, box_rows), 128-byte swizzle
CUtensorMap tmap(CUdeviceptr p, std::uint64_t rows, std::uint64_t cols, unsigned boxCols, unsigned boxRows, bool bf16) {
    CUtensorMap m{};
    const cuuint64_t dims[2]{cols, rows};
    const cuuint64_t strides[1]{cols * 2};
    const cuuint32_t box[2]{boxCols, boxRows};
    const cuuint32_t elem[2]{1, 1};
    CUDA(cuTensorMapEncodeTiled(&m, bf16 ? CU_TENSOR_MAP_DATA_TYPE_BFLOAT16 : CU_TENSOR_MAP_DATA_TYPE_FLOAT16, 2,
                                reinterpret_cast<void*>(p), dims, strides, box, elem, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                CU_TENSOR_MAP_SWIZZLE_128B, CU_TENSOR_MAP_L2_PROMOTION_L2_128B,
                                CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    return m;
}

struct Batch {
    CUgraphExec exec{};
    CUevent begin{}, end{};

    Batch(const CUlaunchConfig& config, CUfunction kernel, void** args, unsigned launches) {
        CUDA(cuEventCreate(&begin, CU_EVENT_DEFAULT));
        CUDA(cuEventCreate(&end, CU_EVENT_DEFAULT));
        CUDA(cuStreamBeginCapture(config.hStream, CU_STREAM_CAPTURE_MODE_THREAD_LOCAL));
        CUDA(cuEventRecordWithFlags(begin, config.hStream, CU_EVENT_RECORD_EXTERNAL));
        for (unsigned launch = 0; launch < launches; ++launch) CUDA(cuLaunchKernelEx(&config, kernel, args, nullptr));
        CUDA(cuEventRecordWithFlags(end, config.hStream, CU_EVENT_RECORD_EXTERNAL));
        CUgraph graph{};
        CUDA(cuStreamEndCapture(config.hStream, &graph));
        CUDA(cuGraphInstantiateWithFlags(&exec, graph, 0));
        CUDA(cuGraphDestroy(graph));
    }
    Batch(const Batch&) = delete;
    Batch& operator=(const Batch&) = delete;
    ~Batch() {
        CUDA(cuGraphExecDestroy(exec));
        CUDA(cuEventDestroy(begin));
        CUDA(cuEventDestroy(end));
    }

    double measure(const Device& gpu, unsigned launches) const {
        CUDA(cuGraphLaunch(exec, gpu.stream));
        gpu.wait();
        float ms{};
        CUDA(cuEventElapsedTime(&ms, begin, end));
        if (!std::isfinite(ms) || ms <= 0) throw std::runtime_error("invalid CUDA event interval");
        return 1000.0 * ms / launches;
    }
};

struct Arm {
    std::string name;
    CUfunction kernel{};
    unsigned threads = 0;  // the module's probe_threads
    std::uint64_t tspin = 0;
    std::array<void*, 9> args{};
};

unsigned threadsOf(CUmodule module) {
    CUdeviceptr p{};
    std::size_t bytes{};
    CUDA(cuModuleGetGlobal(&p, &bytes, module, "probe_threads"));
    if (bytes != 4) throw std::runtime_error("probe_threads is not one 32-bit word");
    std::uint32_t v{};
    CUDA(cuMemcpyDtoH(&v, p, 4));
    return v;
}

}  // namespace

int main(int argc, char** argv) try {
    if (argc < 6) throw std::runtime_error("usage: harness shape rounds timing.csv checks.txt B=b.cubin NAME=arm.cubin ...");
    const Shape shape = shapeOf(argv[1]);
    const unsigned rounds = std::stoul(argv[2]);
    if (rounds < 2 || rounds % 2) throw std::runtime_error("rounds must be even and at least 2");
    const Device gpu;
    std::ofstream checks(argv[4]);

    std::vector<CUmodule> modules;
    std::vector<Arm> arms;
    std::string baseCubin;
    for (int i = 5; i < argc; ++i) {
        const std::string spec = argv[i];
        const auto eq = spec.find('=');
        if (eq == std::string::npos) throw std::runtime_error("arm " + spec + " is not NAME=cubin");
        Arm arm;
        arm.name = spec.substr(0, eq);
        const std::string cubin = spec.substr(eq + 1);
        if (arms.empty() && arm.name != "B") throw std::runtime_error("the first arm must be B");
        if (arms.empty()) baseCubin = cubin;
        modules.push_back(loadProbe(cubin, "unused.cubin"));
        CUDA(cuModuleGetFunction(&arm.kernel, modules.back(), "probe"));
        arm.threads = threadsOf(modules.back());
        arms.push_back(arm);
    }
    {  // R: B's cubin as a module of its own; CAL: B's function with the tail spin (set below)
        Arm r;
        r.name = "R";
        modules.push_back(loadProbe(baseCubin, "unused.cubin"));
        CUDA(cuModuleGetFunction(&r.kernel, modules.back(), "probe"));
        r.threads = threadsOf(modules.back());
        Arm cal;
        cal.name = "CAL";
        cal.kernel = arms[0].kernel;
        cal.threads = arms[0].threads;
        arms.push_back(r);
        arms.push_back(cal);
    }

    // one CTA per SM: the footprint c (dynamic plus static shared, rounded to 128 bytes, plus the driver's reserved
    // bytes) must satisfy 2c > per-SM shared, since the occupancy API reports 1 for any tcgen05.alloc kernel (T053)
    int perSm{}, reserved{};
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
    for (const Arm& arm : arms) {
        int statics{}, regs{}, spill{};
        CUDA(cuFuncSetAttribute(arm.kernel, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, shape.dynamic));
        CUDA(cuFuncGetAttribute(&statics, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, arm.kernel));
        CUDA(cuFuncGetAttribute(&regs, CU_FUNC_ATTRIBUTE_NUM_REGS, arm.kernel));
        CUDA(cuFuncGetAttribute(&spill, CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES, arm.kernel));
        const long c = (long(shape.dynamic) + statics + 127) / 128 * 128 + reserved;
        std::cout << "arm=" << arm.name << " threads=" << arm.threads << " regs=" << regs << " local_bytes=" << spill
                  << " footprint=" << c << " per_sm=" << perSm << '\n';
        if (2 * c <= perSm) throw std::runtime_error("the footprint does not keep one CTA per SM");
        if (arm.threads != shape.threads && arm.threads != shape.threads + 32)
            throw std::runtime_error("arm " + arm.name + ": probe_threads is neither the shape's threads nor 32 more");
    }

    // inputs, maps and outputs
    std::vector<CUdeviceptr> buffers;
    CUtensorMap maps[3]{};
    CUdeviceptr out{}, log{}, dst{};
    const unsigned ctas = 2 * shape.tiles();
    if (shape.kernel == 1) {
        const std::uint64_t rows = std::uint64_t(shape.heads) * shape.nq * 512;
        for (int t = 0; t < 3; ++t) {
            buffers.push_back(input(rows * 128, true, t + 1));
            maps[t] = tmap(buffers.back(), rows, 128, 64, t == 0 ? 128 : 64, true);
        }
        CUDA(cuMemAlloc(&dst, rows * 128 * 2));
    } else {
        for (int t = 0; t < 2; ++t) {
            buffers.push_back(input(8192ull * 8192, false, t + 1));
            maps[t] = tmap(buffers.back(), 8192, 8192, 64, 128, false);
        }
        maps[2] = maps[1];
        CUDA(cuMemAlloc(&dst, 8192ull * 8192 * 2));
    }
    CUDA(cuMemAlloc(&out, 64ull * ctas));
    CUDA(cuMemAlloc(&log, 2048ull * ctas));
    unsigned nq = shape.nq, heads = shape.heads;
    for (Arm& arm : arms) arm.args = {&maps[0], &maps[1], &maps[2], &out, &log, &dst, &nq, &heads, &arm.tspin};

    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = 2;
    attr.value.clusterDim.y = 1;
    attr.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = ctas;
    config.gridDimY = config.gridDimZ = 1;
    config.blockDimX = shape.threads;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = shape.dynamic;
    config.hStream = gpu.stream;
    config.attrs = &attr;
    config.numAttrs = 1;
    const auto configOf = [&](const Arm& arm) {  // the arm's own block size
        CUlaunchConfig own = config;
        own.blockDimX = arm.threads;
        return own;
    };
    std::cout << "shape=" << shape.name << " kernel=" << shape.kernel << " tiles=" << shape.tiles() << " ctas=" << ctas
              << " threads=" << shape.threads << " dynamic=" << shape.dynamic << " launches_per_sample="
              << shape.launches << " rounds=" << rounds << std::endl;

    using Row = std::array<std::uint32_t, 16>;
    std::vector<Row> rows(ctas);
    std::vector<std::int32_t> logs(512ull * ctas);
    const auto u64 = [](const Row& r, int w) { return r[w] | std::uint64_t(r[w + 1]) << 32; };
    const auto nkv = [&](unsigned x) {  // the probe's DECODE: cluster x / 2, query block nq - 1 - c / heads
        const unsigned c = x / 2, qb = shape.nq - 1 - c / shape.heads;
        return 4 * (qb + 1);
    };
    int failed = 0;
    // one launch of an arm, then its checks; returns the cycles per nanosecond of thread 0 of the first CTA that ran
    const auto runCheck = [&](const Arm& arm, const char* when) {
        CUDA(cuMemsetD32Async(out, 0, 16ull * ctas, gpu.stream));
        CUDA(cuMemsetD32Async(log, 0xffffffffu, 512ull * ctas, gpu.stream));
        checks << arm.name << ' ' << when << ": launching" << std::endl;
        const CUlaunchConfig own = configOf(arm);
        CUDA(cuLaunchKernelEx(&own, arm.kernel, const_cast<void**>(arm.args.data()), nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, 64ull * ctas));
        CUDA(cuMemcpyDtoH(logs.data(), log, 2048ull * ctas));
        unsigned ran = 0, taken = 0, sameSm = 0, badRank = 0, roleMismatch = 0, countMismatch = 0, truncated = 0;
        std::vector<unsigned> seen(shape.tiles());
        std::set<std::uint32_t> full0[2];
        std::vector<int> rolesBoth = shape.kernel == 1 ? std::vector<int>{0, 1, 2, 4, 5, 6}
                                                       : std::vector<int>{0, 1, 4, 5};
        std::vector<int> rolesEven = shape.kernel == 1 ? std::vector<int>{} : std::vector<int>{2, 3};
        const bool rwarp = arm.threads == shape.threads + 32;  // the added warp logs as role 7: fa4 both CTAs, GEMM even
        if (rwarp) (shape.kernel == 1 ? rolesBoth : rolesEven).push_back(7);
        for (unsigned c = 0; c < ctas / 2; ++c) {
            const Row &r0 = rows[2 * c], &r1 = rows[2 * c + 1];
            if (r0[1] == 0 && r1[1] == 0) continue;  // canceled: never ran
            ++ran;
            if (r0[1] != 1 || r1[1] != 2) ++badRank;
            if (r0[2] == r1[2]) ++sameSm;
            full0[0].insert(r0[3]);
            full0[1].insert(r1[3]);
            const std::int32_t* sched = &logs[std::size_t(2 * c) * 512 + 64];
            const unsigned n = r0[0];  // responses read, the last one not a tile
            if (n == 0 || n > 64) {
                ++truncated;
                continue;
            }
            std::vector<unsigned> tiles{2 * c};
            for (unsigned i = 0; i + 1 < n; ++i) tiles.push_back(unsigned(sched[i]));
            if (sched[n - 1] != -1) ++roleMismatch;
            unsigned fills = 0;
            for (unsigned x : tiles) {
                if (x % 2 || x / 2 >= shape.tiles()) {
                    ++roleMismatch;
                    continue;
                }
                ++seen[x / 2];
                ++taken;
                fills += shape.kernel == 1 ? 2 * nkv(x) : 128;
            }
            for (int k = 0; k < 2; ++k) {
                const Row& rk = k ? r1 : r0;
                std::vector<int> roles = rolesBoth;
                if (k == 0) roles.insert(roles.end(), rolesEven.begin(), rolesEven.end());
                for (int role : roles) {
                    const std::int32_t* l = &logs[std::size_t(2 * c + k) * 512 + 64 * role];
                    if (!std::equal(l, l + n, &logs[std::size_t(2 * c) * 512 + 64])) ++roleMismatch;
                }
                if (k == 1 && rk[0] != n) ++roleMismatch;
                if (rk[12] != fills || rk[13] != tiles.size()) ++countMismatch;
                if (k == 0 && rk[14] != tiles.size()) ++countMismatch;
                // the added warp's FULL waits: every KV (or GEMM) fill and fa4's two Q fills per tile, in the even CTA
                const unsigned waits = rwarp && k == 0 ? fills + (shape.kernel == 1 ? 2 * unsigned(tiles.size()) : 0) : 0;
                if (rk[15] != waits) ++countMismatch;
            }
        }
        unsigned dup = 0, missing = 0;
        for (unsigned v : seen) {
            dup += v > 1;
            missing += v == 0;
        }
        const bool ok = ran > 0 && !badRank && !sameSm && !roleMismatch && !countMismatch && !truncated && !dup && !missing;
        if (!ok) ++failed;
        std::ostringstream f0;
        for (int k = 0; k < 2; ++k) {
            f0 << " full0_rank" << k << '=';
            for (auto v : full0[k]) f0 << std::hex << "0x" << v << std::dec << ',';
        }
        checks << arm.name << ' ' << when << ": clusters_ran=" << ran << " tiles=" << taken << '/' << shape.tiles()
               << " dup=" << dup << " missing=" << missing << " bad_rank=" << badRank << " same_sm=" << sameSm
               << " role_mismatch=" << roleMismatch << " count_mismatch=" << countMismatch << " truncated=" << truncated
               << f0.str() << " ok=" << ok << std::endl;
        unsigned first = 0;  // the clock of the first cluster that ran (cluster 0 unless try_cancel took it first)
        while (first + 2 < ctas && rows[first][1] == 0) first += 2;
        const Row& z = rows[first];
        const double ns = double(u64(z, 10) - u64(z, 8));
        return ns > 0 ? double(u64(z, 6) - u64(z, 4)) / ns : 0.0;
    };

    for (const Arm& arm : arms) runCheck(arm, "before timing");
    if (failed) checks << "an arm failed its checks before timing" << std::endl;

    // the calibration: CAL is B plus a tail spin of 1% of B's median launch time over 11 untimed samples, at the clock
    // of one more launch of B right after them (warm)
    double cyclesPerNs = 0;
    {
        Batch probe(configOf(arms[0]), arms[0].kernel, arms[0].args.data(), shape.launches);
        std::vector<double> t;
        for (int i = 0; i < 11; ++i) t.push_back(probe.measure(gpu, shape.launches));
        std::nth_element(t.begin(), t.begin() + 5, t.end());
        const double us = t[5];
        cyclesPerNs = runCheck(arms[0], "warm clock");
        arms.back().tspin = std::uint64_t(std::llround(0.01 * us * 1000.0 * cyclesPerNs));
        std::cout << "calibration b_us=" << us << " cycles_per_ns=" << cyclesPerNs << " tspin_cycles="
                  << arms.back().tspin << std::endl;
        if (cyclesPerNs <= 0) throw std::runtime_error("no clock reading from the first CTA that ran");
    }

    {
        std::vector<std::unique_ptr<Batch>> batches;
        for (Arm& arm : arms)
            batches.push_back(std::make_unique<Batch>(configOf(arm), arm.kernel, arm.args.data(), shape.launches));
        const std::size_t others = arms.size() - 1;
        auto timeRound = [&](unsigned round) {
            std::vector<std::size_t> order(others);
            for (std::size_t k = 0; k < others; ++k) order[k] = 1 + (k + round / 2) % others;
            std::vector<std::array<double, 2>> times(arms.size());  // {own, adjacent baseline}
            const bool even = round % 2 == 0;
            for (std::size_t k = 0; k < others; k += 2) {
                const std::size_t first = order[k], second = k + 1 < others ? order[k + 1] : 0;
                if (!second) {
                    if (!even) times[first][1] = batches[0]->measure(gpu, shape.launches);
                    times[first][0] = batches[first]->measure(gpu, shape.launches);
                    if (even) times[first][1] = batches[0]->measure(gpu, shape.launches);
                    continue;
                }
                const std::size_t lead = even ? first : second, tail = even ? second : first;
                times[lead][0] = batches[lead]->measure(gpu, shape.launches);
                times[lead][1] = batches[0]->measure(gpu, shape.launches);
                times[tail][1] = batches[0]->measure(gpu, shape.launches);
                times[tail][0] = batches[tail]->measure(gpu, shape.launches);
            }
            return times;
        };
        unsigned warm = 0;
        for (const auto start = std::chrono::steady_clock::now();
             warm % 2 || std::chrono::steady_clock::now() - start < std::chrono::seconds(1); ++warm)
            timeRound(warm);
        std::cout << "warmup_rounds=" << warm << std::endl;
        std::ofstream samples(argv[3]);
        samples << "round";
        for (std::size_t arm = 1; arm < arms.size(); ++arm)
            samples << ',' << arms[arm].name << "_base_us," << arms[arm].name << "_us";
        samples << '\n' << std::setprecision(10);
        for (unsigned round = 0; round < rounds; ++round) {
            const auto times = timeRound(round);
            samples << round;
            for (std::size_t arm = 1; arm < arms.size(); ++arm) samples << ',' << times[arm][1] << ',' << times[arm][0];
            samples << std::endl;
            if (!samples) throw std::runtime_error("could not write timing samples");
        }
    }
    for (const Arm& arm : arms) runCheck(arm, "after timing");
    for (auto module : modules) CUDA(cuModuleUnload(module));
    for (auto b : buffers) CUDA(cuMemFree(b));
    CUDA(cuMemFree(dst));
    CUDA(cuMemFree(log));
    CUDA(cuMemFree(out));
    std::cout << "DONE failed_checks=" << failed << std::endl;
    return failed ? 4 : 0;
} catch (const std::exception& error) {
    std::cerr << "cta2-price: " << error.what() << '\n';
    return 1;
}
