#include "../common/driver.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

#include "witness.hpp"

namespace {

constexpr unsigned kHeadDim = 128;

std::uint16_t toBf16(float value) {  // round to nearest even; the inputs are finite
    std::uint32_t bits;
    std::memcpy(&bits, &value, 4);
    bits += 0x7fffu + ((bits >> 16) & 1u);
    return static_cast<std::uint16_t>(bits >> 16);
}

float fromBf16(std::uint16_t half) {
    const std::uint32_t bits = static_cast<std::uint32_t>(half) << 16;
    float value;
    std::memcpy(&value, &bits, 4);
    return value;
}

std::uint32_t mix(std::uint64_t x) {
    x ^= x >> 33;
    x *= 0xff51afd7ed558ccdull;
    x ^= x >> 33;
    x *= 0xc4ceb9fe1a85ec53ull;
    x ^= x >> 33;
    return static_cast<std::uint32_t>(x);
}

// Input tensor t (0 Q, 1 K, 2 V) at (batch b, row s, head h, column d): a mean that differs between (b, h) pairs, so a
// misplaced head or batch shows in every output row, plus noise in [-0.5, 0.5), rounded to bf16.
float input(const Shape& shape, unsigned t, unsigned b, unsigned s, unsigned h, unsigned d) {
    const unsigned bh = b * shape.heads + h;
    const double mean = t == 0 ? static_cast<int>(bh * 7 % 13) / 16.0 - 6 / 16.0
                      : t == 1 ? static_cast<int>(bh * 5 % 11) / 16.0 - 5 / 16.0
                               : static_cast<int>(bh * 3 % 17) / 8.0 - 1.0;
    const std::uint64_t key = ((((std::uint64_t{t} * 4096 + b) * 65536 + s) * 1024 + h) * 256) + d;
    const double noise = mix(key) / 4294967296.0 - 0.5;
    return fromBf16(toBf16(static_cast<float>(mean + noise)));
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

}  // namespace

int main(int argc, char** argv) try {
    if (argc < 7) {
        throw std::runtime_error("usage: bench shape timing.csv rounds checks.txt B=base.cubin ARM=arm.cubin ...");
    }
    const std::string shapeName = argv[1];
    const Shape* found = nullptr;
    for (const Shape& candidate : kShapes) {
        if (shapeName == candidate.name) found = &candidate;
    }
    if (!found) throw std::runtime_error("unknown shape " + shapeName);
    const Shape& shape = *found;
    const unsigned rounds = std::stoul(argv[3]);
    std::vector<std::pair<std::string, std::string>> arms;  // the baseline first
    for (int index = 5; index < argc; ++index) {
        const std::string arg = argv[index];
        const auto equals = arg.find('=');
        if (equals == std::string::npos || equals == 0) throw std::runtime_error("arm argument is not NAME=cubin: " + arg);
        arms.emplace_back(arg.substr(0, equals), arg.substr(equals + 1));
    }
    if (arms.size() < 2 || arms[0].first != "B") throw std::runtime_error("the first arm must be B");
    std::ofstream checks(argv[4]);

    const Device gpu;
    int major{}, minor{};
    CUDA(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, gpu.dev));
    if (major != 10 || minor != 3 || gpu.sms != 148) {
        throw std::runtime_error("timing requires a B300 (compute capability 10.3, 148 visible SMs)");
    }
    char bus[32]{};
    CUDA(cuDeviceGetPCIBusId(bus, sizeof bus, gpu.dev));
    std::cout << "shape=" << shape.name << " batch=" << shape.batch << " heads=" << shape.heads
              << " seqlen_q=" << shape.seqlenQ << " seqlen_k=" << shape.seqlenK << " grid=" << shape.grid[0] << 'x'
              << shape.grid[1] << 'x' << shape.grid[2] << " pci_bus_id=" << bus << " rounds=" << rounds
              << " launches_per_batch=" << shape.launches << std::endl;

    // Inputs, (batch, row, head, column) with the column contiguous, as the tensor maps describe them.
    const std::size_t rowsQ = std::size_t{shape.batch} * shape.seqlenQ * shape.heads;
    const std::size_t rowsK = std::size_t{shape.batch} * shape.seqlenK * shape.heads;
    std::array<CUdeviceptr, 4> tensors{};  // Q, K, V, O
    const std::array<std::size_t, 4> rows{rowsQ, rowsK, rowsK, rowsQ};
    const std::array<unsigned, 4> lengths{shape.seqlenQ, shape.seqlenK, shape.seqlenK, shape.seqlenQ};
    for (unsigned t = 0; t < 4; ++t) {
        CUDA(cuMemAlloc(&tensors[t], rows[t] * kHeadDim * 2));
        if (t == 3) continue;
        std::vector<std::uint16_t> host(rows[t] * kHeadDim);
        std::size_t at = 0;
        for (unsigned b = 0; b < shape.batch; ++b)
            for (unsigned s = 0; s < lengths[t]; ++s)
                for (unsigned h = 0; h < shape.heads; ++h)
                    for (unsigned d = 0; d < kHeadDim; ++d) host[at++] = toBf16(input(shape, t, b, s, h, d));
        CUDA(cuMemcpyHtoD(tensors[t], host.data(), host.size() * 2));
    }
    const std::size_t lseCount = std::size_t{shape.batch} * shape.heads * shape.seqlenQ;
    CUdeviceptr lse{};
    CUDA(cuMemAlloc(&lse, lseCount * 4));

    std::array<unsigned char, kParamBytes> params{};
    std::memcpy(params.data(), shape.params, kParamBytes);
    std::array<unsigned, kParams> offsets{};
    for (unsigned index = 1; index < kParams; ++index) offsets[index] = offsets[index - 1] + kParamSize[index - 1];
    std::memcpy(params.data() + offsets[kLseParam], &lse, sizeof lse);
    for (unsigned t = 0; t < 4; ++t) {
        CUtensorMap map{};
        static_assert(sizeof map == 128);
        const cuuint64_t dims[4]{kHeadDim, lengths[t], shape.heads, shape.batch};
        const cuuint64_t strides[3]{std::uint64_t{shape.heads} * kHeadDim * 2, kHeadDim * 2,
                                    std::uint64_t{lengths[t]} * shape.heads * kHeadDim * 2};
        const cuuint32_t box[4]{64, 128, 1, 1}, elementStrides[4]{1, 1, 1, 1};
        CUDA(cuTensorMapEncodeTiled(&map, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, 4, reinterpret_cast<void*>(tensors[t]),
                                    dims, strides, box, elementStrides, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                    CU_TENSOR_MAP_SWIZZLE_128B, CU_TENSOR_MAP_L2_PROMOTION_L2_128B,
                                    CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        if (kParamSize[kMapParam[t]] != sizeof map) throw std::runtime_error("tensor-map parameter size");
        std::memcpy(params.data() + offsets[kMapParam[t]], &map, sizeof map);
    }
    std::array<void*, kParams> args{};
    for (unsigned index = 0; index < kParams; ++index) args[index] = params.data() + offsets[index];

    CUlaunchAttribute cluster{};
    cluster.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    cluster.value.clusterDim.x = cluster.value.clusterDim.y = cluster.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = shape.grid[0];
    config.gridDimY = shape.grid[1];
    config.gridDimZ = shape.grid[2];
    config.blockDimX = kThreads;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = kShared;
    config.hStream = gpu.stream;
    config.attrs = &cluster;
    config.numAttrs = 1;

    std::vector<CUmodule> modules(arms.size());
    std::vector<CUfunction> kernels(arms.size());
    for (std::size_t arm = 0; arm < arms.size(); ++arm) {
        CUDA(cuModuleLoad(&modules[arm], arms[arm].second.c_str()));
        CUDA(cuModuleGetFunction(&kernels[arm], modules[arm], kEntry));
        CUDA(cuFuncSetAttribute(kernels[arm], CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kShared));
    }

    // Output check, outside timing: poison O and LSE, launch once, read both back. B's output is checked against a
    // double-precision reference on sampled rows and must leave nothing unwritten; every other arm's must equal B's bit
    // for bit (the edits change no arithmetic). B is compared with its own first output after timing too.
    std::vector<std::uint16_t> outO(rowsQ * kHeadDim), goldO;
    std::vector<std::uint32_t> outL(lseCount), goldL;
    auto runOnce = [&](std::size_t arm) {
        CUDA(cuMemsetD16Async(tensors[3], 0xffff, rowsQ * kHeadDim, gpu.stream));
        CUDA(cuMemsetD32Async(lse, 0xffffffff, lseCount, gpu.stream));
        CUDA(cuLaunchKernelEx(&config, kernels[arm], args.data(), nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(outO.data(), tensors[3], outO.size() * 2));
        CUDA(cuMemcpyDtoH(outL.data(), lse, outL.size() * 4));
    };
    auto reference = [&] {
        std::vector<std::array<unsigned, 2>> heads{{0, 0}, {shape.batch - 1, shape.heads - 1},
                                                   {shape.batch / 2, (shape.heads / 2 + 1) % shape.heads}};
        std::sort(heads.begin(), heads.end());
        heads.erase(std::unique(heads.begin(), heads.end()), heads.end());
        std::vector<unsigned> picks{0, 1, 2, 127, 128, 255, 256, shape.seqlenQ / 2 + 1, shape.seqlenQ - 2,
                                    shape.seqlenQ - 1};
        std::sort(picks.begin(), picks.end());
        picks.erase(std::unique(picks.begin(), picks.end()), picks.end());
        double worstO = 0, worstL = 0;
        unsigned checked = 0, failed = 0;
        for (const auto& [b, h] : heads) {
            for (unsigned i : picks) {
                if (i >= shape.seqlenQ) continue;
                const unsigned visible = std::min(shape.seqlenK, i + 1 + (shape.seqlenK - shape.seqlenQ));
                std::vector<double> q(kHeadDim), score(visible), o(kHeadDim, 0.0);
                for (unsigned d = 0; d < kHeadDim; ++d) q[d] = input(shape, 0, b, i, h, d);
                double top = -INFINITY;
                for (unsigned j = 0; j < visible; ++j) {
                    double dot = 0;
                    for (unsigned d = 0; d < kHeadDim; ++d) dot += q[d] * input(shape, 1, b, j, h, d);
                    score[j] = kScale * dot;
                    top = std::max(top, score[j]);
                }
                double sum = 0;
                for (unsigned j = 0; j < visible; ++j) {
                    const double p = std::exp(score[j] - top);
                    sum += p;
                    for (unsigned d = 0; d < kHeadDim; ++d) o[d] += p * input(shape, 2, b, j, h, d);
                }
                const std::size_t row = (std::size_t{b} * shape.seqlenQ + i) * shape.heads + h;
                for (unsigned d = 0; d < kHeadDim; ++d) {
                    const double want = o[d] / sum, got = fromBf16(outO[row * kHeadDim + d]);
                    const double error = std::fabs(got - want);
                    worstO = std::max(worstO, std::isfinite(got) ? error : INFINITY);
                    if (!(error <= 0.02 + 0.02 * std::fabs(want))) ++failed;
                }
                float gotL;
                std::memcpy(&gotL, &outL[(std::size_t{b} * shape.heads + h) * shape.seqlenQ + i], 4);
                const double wantL = top + std::log(sum), errorL = std::fabs(gotL - wantL);
                worstL = std::max(worstL, std::isfinite(gotL) ? errorL : INFINITY);
                if (!(errorL <= 0.02 + 0.001 * std::fabs(wantL))) ++failed;
                ++checked;
            }
        }
        std::size_t unwritten = 0;
        for (auto word : outO) unwritten += std::isnan(fromBf16(word));
        for (auto word : outL) unwritten += (word & 0x7f800000u) == 0x7f800000u && (word & 0x7fffffu);
        checks << "reference B: " << checked << " rows, max |O - ref| " << worstO << ", max |LSE - ref| " << worstL
               << ", " << failed << " values outside tolerance, " << unwritten << " NaN words left in O and LSE\n";
        return failed == 0 && unwritten == 0;
    };
    unsigned differing = 0;
    bool referenceFailed = false;
    auto compare = [&](const char* when) {
        for (std::size_t arm = 0; arm < arms.size(); ++arm) {
            // Named before the launch, so that a launch the host watchdog stops (driver.hpp) is located.
            std::cout << when << ": launching " << arms[arm].first << std::endl;
            checks << when << ": launching " << arms[arm].first << std::endl;
            runOnce(arm);
            if (goldO.empty()) {
                // A failure is reported and the run goes on: the arms still run the same launch, so their ratios stand,
                // but the launch then computes something other than the attention assumed here.
                if (!reference()) referenceFailed = true;
                goldO = outO;
                goldL = outL;
                continue;
            }
            std::size_t diff = 0;
            for (std::size_t i = 0; i < outO.size(); ++i) diff += outO[i] != goldO[i];
            for (std::size_t i = 0; i < outL.size(); ++i) diff += outL[i] != goldL[i];
            checks << when << ' ' << arms[arm].first << ": " << (diff ? "differs from B in " + std::to_string(diff) +
                                                                            " words" : std::string("identical to B"))
                   << '\n';
            if (diff) ++differing;
        }
        checks.flush();
    };
    compare("before timing");

    {
        std::vector<std::unique_ptr<Batch>> batches;
        for (std::size_t arm = 0; arm < arms.size(); ++arm) {
            batches.push_back(std::make_unique<Batch>(config, kernels[arm], args.data(), shape.launches));
        }
        const std::size_t others = arms.size() - 1;
        // One round times every other arm once, each next to its own baseline batch: the arms rotate by one place every
        // two rounds and are taken in pairs, X B B Y on even rounds and Y B B X on odd ones (EPRICE1's order; an odd arm
        // out X B, then B X), so each arm is as often first beside its B (that B after a module switch) as last (that B
        // after a B), and a steady drift or a module switch weighs on all alike, the A/A arm R included.
        auto timeRound = [&](unsigned round) {
            std::vector<std::size_t> order(others);
            for (std::size_t k = 0; k < others; ++k) order[k] = 1 + (k + round / 2) % others;
            std::vector<std::array<double, 2>> times(arms.size());  // {own, adjacent baseline}
            const bool even = round % 2 == 0;
            for (std::size_t k = 0; k < others; k += 2) {
                const std::size_t first = order[k], second = k + 1 < others ? order[k + 1] : 0;
                if (!second) {  // an odd arm out: X B on even rounds, B X on odd ones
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
             warm % 2 || std::chrono::steady_clock::now() - start < std::chrono::seconds(1); ++warm) {
            timeRound(warm);
        }
        std::cout << "warmup_rounds=" << warm << '\n';
        std::ofstream samples(argv[2]);
        samples << "round";
        for (std::size_t arm = 1; arm < arms.size(); ++arm) {
            samples << ',' << arms[arm].first << "_base_us," << arms[arm].first << "_us";
        }
        samples << '\n' << std::setprecision(10);
        const auto now = [] {
            return std::chrono::duration<double>(std::chrono::system_clock::now().time_since_epoch()).count();
        };
        std::cout << std::fixed << std::setprecision(3) << "timed_from=" << now() << '\n';
        for (unsigned round = 0; round < rounds; ++round) {
            const auto times = timeRound(round);
            samples << round;
            for (std::size_t arm = 1; arm < arms.size(); ++arm) samples << ',' << times[arm][1] << ',' << times[arm][0];
            samples << std::endl;
            if (!samples) throw std::runtime_error("could not write timing samples");
        }
        std::cout << "timed_to=" << now() << '\n';
    }
    compare("after timing");
    for (auto module : modules) CUDA(cuModuleUnload(module));
    for (auto tensor : tensors) CUDA(cuMemFree(tensor));
    CUDA(cuMemFree(lse));
    std::cout << "DONE differing_checks=" << differing << " reference_failed=" << referenceFailed << '\n';
    return referenceFailed ? 5 : differing ? 4 : 0;
} catch (const std::exception& error) {
    std::cerr << "hwprice4: " << error.what() << '\n';
    return 1;
}
