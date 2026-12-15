// cta2-whole harness: times the whole captured fa4-clc-causal-2cta kernel and its edited arms. Read README.md first.
// usage: harness shape rounds timing.csv checks.txt B=b.cubin NAME=arm.cubin[@threads] ... CAL=cal.cubin
//   shape: a captured launch of ../cta2-launch/launches.hpp (witness, witness_wrap, production, f4k, f8k), run with its
//   captured parameter bytes, grid, cluster, shared memory and launch attributes; the live LSE address is patched
//   into param_4+0, and the four tensor maps are this driver's cuTensorMapEncodeTiled of the captured geometry
//   (TMAPS=driver, the default) or the captured bytes with the live address in word 0, as ../cta2-launch/harness.cpp
//   does (TMAPS=captured); the words where the two differ are recorded. The first arm is B, the kernel as captured;
//   an arm's threads are 512 unless given (W and G4: 544). R, B's cubin loaded again as its own module (the A/A
//   control), is added; CAL must be given: B plus a start spin of lachesis_cal[0] clock64 cycles, set here to 1% of
//   B's launch time.
// Checks (checks.txt, one line per arm, before and after timing): every arm's O and LSE against FA4's causal reference
// in double precision (../cta2-launch's rows and tolerance: |O - ref| <= 0.02 + 2% |ref|, |LSE - ref| <= 0.02 +
// 0.1% |ref|) with no poison word left; every other arm's O and LSE against B's, bit for bit (diff_O, diff_LSE), and,
// where they differ, element by element within that same tolerance of B's (match=tolerance). ok=1 when B and the arm
// meet the reference and the arm is bitwise equal to B, or, for W and G4 only (the softmax at 128 registers), within
// tolerance of it; B after timing must equal B before.
// Timing (T1448's and hwprice4's order): a sample is CUDA-event time per launch over a CUDA graph of L launches, L
// chosen once from B's time so a sample takes about 4 ms; a round times every other arm once beside its own B batch,
// the arms rotating by one place every two rounds and taken in pairs, X B B Y on even rounds and Y B B X on odd ones
// (an odd arm out X B, then B X). At least a second of untimed rounds first, then `rounds` rounds into timing.csv (per
// arm: its B's microseconds, then its own).
// Exit 1 on a CUDA error or bad geometry, 4 if an arm fails a check.
#include "../common/driver.hpp"
#include "../cta2-launch/launches.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <iomanip>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <utility>
#include <vector>

namespace {

// ../cta2-launch/harness.cpp's input generator and reference: the same logic, reformatted, the reference made a function
// (that file is the capture side's)
std::uint16_t toBf16(float value) {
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

std::uint16_t inputBf16Bits(unsigned heads, unsigned t, unsigned b, unsigned s, unsigned h, unsigned d) {
    const unsigned bh = b * heads + h;
    const double mean = t == 0 ? static_cast<int>(bh * 7 % 13) / 16.0 - 6.0 / 16.0
                      : t == 1 ? static_cast<int>(bh * 5 % 11) / 16.0 - 5.0 / 16.0
                               : static_cast<int>(bh * 3 % 17) / 8.0 - 1.0;
    const std::uint64_t key = ((((std::uint64_t{t} * 4096 + b) * 65536 + s) * 1024 + h) * 256) + d;
    const double noise = mix(key) / 4294967296.0 - 0.5;
    return toBf16(static_cast<float>(mean + noise));
}

float inputVal(unsigned heads, unsigned t, unsigned b, unsigned s, unsigned h, unsigned d) {
    return fromBf16(inputBf16Bits(heads, t, b, s, h, d));
}

void fillHostTensor(std::vector<std::uint16_t>& host, unsigned batch, unsigned seqlen, unsigned heads, unsigned t) {
    const std::size_t sliceCount = std::size_t{batch} * seqlen;
    const unsigned workers = std::min<unsigned>(8u, std::max(1u, std::thread::hardware_concurrency()));
    std::vector<std::thread> pool;
    for (unsigned w = 0; w < workers; ++w) {
        const std::size_t begin = sliceCount * w / workers, end = sliceCount * (w + 1) / workers;
        pool.emplace_back([&, begin, end] {
            for (std::size_t idx = begin; idx < end; ++idx) {
                const unsigned b = static_cast<unsigned>(idx / seqlen), s = static_cast<unsigned>(idx % seqlen);
                std::size_t at = idx * heads * kHeadDim;
                for (unsigned h = 0; h < heads; ++h)
                    for (unsigned d = 0; d < kHeadDim; ++d) host[at++] = inputBf16Bits(heads, t, b, s, h, d);
            }
        });
    }
    for (auto& th : pool) th.join();
}

// the reference rows and tolerance of ../cta2-launch/harness.cpp; returns values outside tolerance, NaN words left
std::pair<unsigned, std::size_t> checkReference(const CapturedLaunch& cap, const std::vector<std::uint16_t>& outO,
                                                const std::vector<std::uint32_t>& outL, double& worstO, double& worstL,
                                                unsigned& checkedRows) {
    std::vector<std::array<unsigned, 2>> headPicks;
    std::vector<unsigned> rowPicks;
    if (cap.exhaustiveRef) {
        for (unsigned b = 0; b < cap.batch; ++b)
            for (unsigned h = 0; h < cap.heads; ++h) headPicks.push_back({b, h});
        for (unsigned i = 0; i < cap.seqlenQ; ++i) rowPicks.push_back(i);
    } else {
        headPicks = {{0, 0}, {cap.batch - 1, cap.heads - 1}, {cap.batch / 2, (cap.heads / 2 + 1) % cap.heads}};
        std::sort(headPicks.begin(), headPicks.end());
        headPicks.erase(std::unique(headPicks.begin(), headPicks.end()), headPicks.end());
        rowPicks = {0, 1, 2, 127, 128, 129, 255, 256, 257, 383, 384, 385, 511, 512,
                    cap.seqlenQ / 2 + 1, cap.seqlenQ - 2, cap.seqlenQ - 1};
        rowPicks.erase(std::remove_if(rowPicks.begin(), rowPicks.end(), [&](unsigned r) { return r >= cap.seqlenQ; }),
                       rowPicks.end());
        std::sort(rowPicks.begin(), rowPicks.end());
        rowPicks.erase(std::unique(rowPicks.begin(), rowPicks.end()), rowPicks.end());
    }
    worstO = worstL = 0.0;
    checkedRows = 0;
    unsigned failedVals = 0;
    for (const auto& [b, h] : headPicks) {
        std::vector<double> kMat(std::size_t{cap.seqlenK} * kHeadDim), vMat(std::size_t{cap.seqlenK} * kHeadDim);
        for (unsigned j = 0; j < cap.seqlenK; ++j)
            for (unsigned d = 0; d < kHeadDim; ++d) {
                kMat[std::size_t{j} * kHeadDim + d] = inputVal(cap.heads, 1, b, j, h, d);
                vMat[std::size_t{j} * kHeadDim + d] = inputVal(cap.heads, 2, b, j, h, d);
            }
        for (unsigned i : rowPicks) {
            const int maxKey = static_cast<int>(i) + 1 + static_cast<int>(cap.seqlenK) - static_cast<int>(cap.seqlenQ);
            const unsigned visible = maxKey <= 0 ? 0u : std::min<unsigned>(cap.seqlenK, static_cast<unsigned>(maxKey));
            if (visible == 0) continue;
            std::array<double, kHeadDim> qRow{}, oAcc{};
            for (unsigned d = 0; d < kHeadDim; ++d) qRow[d] = inputVal(cap.heads, 0, b, i, h, d);
            std::vector<double> scores(visible);
            double top = -INFINITY;
            for (unsigned j = 0; j < visible; ++j) {
                double dot = 0.0;
                for (unsigned d = 0; d < kHeadDim; ++d) dot += qRow[d] * kMat[std::size_t{j} * kHeadDim + d];
                scores[j] = kScale * dot;
                top = std::max(top, scores[j]);
            }
            double sum = 0.0;
            for (unsigned j = 0; j < visible; ++j) {
                const double p = std::exp(scores[j] - top);
                sum += p;
                for (unsigned d = 0; d < kHeadDim; ++d) oAcc[d] += p * vMat[std::size_t{j} * kHeadDim + d];
            }
            const std::size_t rowIdx = (std::size_t{b} * cap.seqlenQ + i) * cap.heads + h;
            for (unsigned d = 0; d < kHeadDim; ++d) {
                const double want = oAcc[d] / sum, got = fromBf16(outO[rowIdx * kHeadDim + d]);
                const double err = std::fabs(got - want);
                worstO = std::max(worstO, std::isfinite(got) ? err : INFINITY);
                if (!(err <= 0.02 + 0.02 * std::fabs(want))) ++failedVals;
            }
            float gotL{};
            std::memcpy(&gotL, &outL[(std::size_t{b} * cap.heads + h) * cap.seqlenQ + i], 4);
            const double wantL = top + std::log(sum), errL = std::fabs(gotL - wantL);
            worstL = std::max(worstL, std::isfinite(gotL) ? errL : INFINITY);
            if (!(errL <= 0.02 + 0.001 * std::fabs(wantL))) ++failedVals;
            ++checkedRows;
        }
    }
    std::size_t unwritten = 0;
    for (std::uint16_t word : outO) unwritten += std::isnan(fromBf16(word)) ? 1u : 0u;
    for (std::uint32_t word : outL) unwritten += ((word & 0x7f800000u) == 0x7f800000u && (word & 0x7fffffu)) ? 1u : 0u;
    return {failedVals, unwritten};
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
    CUmodule module{};
    CUfunction kernel{};
    unsigned threads = 512;
};

}  // namespace

int main(int argc, char** argv) try {
    if (argc < 7) throw std::runtime_error("usage: harness shape rounds timing.csv checks.txt B=b.cubin NAME=arm.cubin[@threads] ... CAL=cal.cubin");
    const std::string shapeName = argv[1];
    const CapturedLaunch* found = nullptr;
    for (const CapturedLaunch& candidate : kLaunches)
        if (shapeName == candidate.name) found = &candidate;
    if (!found) throw std::runtime_error("unknown captured shape: " + shapeName);
    const CapturedLaunch& cap = *found;
    const unsigned rounds = std::stoul(argv[2]);
    if (rounds < 2 || rounds % 2) throw std::runtime_error("rounds must be even and at least 2");
    std::ofstream checks(argv[4]);
    if (!checks) throw std::runtime_error("cannot open checks file");

    const Device gpu;
    int major{}, minor{};
    CUDA(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, gpu.dev));
    if (major != 10 || minor != 3) throw std::runtime_error("requires a B300 (compute capability 10.3)");

    std::vector<Arm> arms;
    std::string baseCubin;
    int cal = -1;
    for (int i = 5; i < argc; ++i) {
        const std::string spec = argv[i];
        const auto eq = spec.find('=');
        if (eq == std::string::npos || eq == 0) throw std::runtime_error("arm " + spec + " is not NAME=cubin[@threads]");
        Arm arm;
        arm.name = spec.substr(0, eq);
        std::string file = spec.substr(eq + 1);
        const auto at = file.rfind('@');
        if (at != std::string::npos) {
            arm.threads = std::stoul(file.substr(at + 1));
            file = file.substr(0, at);
        }
        if (arms.empty() && arm.name != "B") throw std::runtime_error("the first arm must be B");
        if (arm.name == "R") throw std::runtime_error("R is added here, from B's cubin");
        if (arms.empty()) baseCubin = file;
        if (arm.name == "CAL") cal = static_cast<int>(arms.size());
        arm.module = loadProbe(file, "unused.cubin");
        CUDA(cuModuleGetFunction(&arm.kernel, arm.module, kEntry));
        arms.push_back(arm);
    }
    if (cal < 0) throw std::runtime_error("CAL=cal.cubin is required");
    {
        Arm r;
        r.name = "R";
        r.module = loadProbe(baseCubin, "unused.cubin");
        CUDA(cuModuleGetFunction(&r.kernel, r.module, kEntry));
        arms.insert(arms.begin() + 1, r);
        ++cal;
    }
    CUdeviceptr calWords{};
    std::size_t calBytes{};
    CUDA(cuModuleGetGlobal(&calWords, &calBytes, arms[cal].module, "lachesis_cal"));
    if (calBytes != 40) throw std::runtime_error("lachesis_cal is not five 64-bit words");

    // one CTA per SM, as captured: dynamic plus static shared memory, rounded to 128 bytes, plus the driver's reserved
    // bytes, c, with 2c above the SM's shared memory
    int perSm{}, reserved{};
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
    for (const Arm& arm : arms) {
        int statics{}, regs{}, spill{}, maxThreads{};
        CUDA(cuFuncSetAttribute(arm.kernel, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, kDynSharedBytes));
        CUDA(cuFuncSetAttribute(arm.kernel, CU_FUNC_ATTRIBUTE_NON_PORTABLE_CLUSTER_SIZE_ALLOWED, 1));
        CUDA(cuFuncGetAttribute(&statics, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, arm.kernel));
        CUDA(cuFuncGetAttribute(&regs, CU_FUNC_ATTRIBUTE_NUM_REGS, arm.kernel));
        CUDA(cuFuncGetAttribute(&spill, CU_FUNC_ATTRIBUTE_LOCAL_SIZE_BYTES, arm.kernel));
        CUDA(cuFuncGetAttribute(&maxThreads, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, arm.kernel));
        const long c = (long(kDynSharedBytes) + statics + 127) / 128 * 128 + reserved;
        std::cout << "arm=" << arm.name << " threads=" << arm.threads << " max_threads=" << maxThreads << " regs=" << regs
                  << " local_bytes=" << spill << " footprint=" << c << " per_sm=" << perSm << '\n';
        if (2 * c <= perSm) throw std::runtime_error("the footprint does not keep one CTA per SM");
        if (arm.threads != 512 && arm.threads != 544) throw std::runtime_error("arm " + arm.name + ": threads are 512 or 544");
        if (maxThreads < int(arm.threads)) throw std::runtime_error("arm " + arm.name + ": its function allows fewer threads");
    }

    // inputs, outputs and the captured parameters with the live addresses (../cta2-launch/harness.cpp's procedure)
    const std::size_t rowsQ = std::size_t{cap.batch} * cap.seqlenQ * cap.heads;
    const std::size_t rowsK = std::size_t{cap.batch} * cap.seqlenK * cap.heads;
    const std::size_t lseCount = std::size_t{cap.batch} * cap.heads * cap.seqlenQ;
    const std::array<unsigned, 4> lengths{cap.seqlenQ, cap.seqlenK, cap.seqlenK, cap.seqlenQ};
    std::array<CUdeviceptr, 4> tensors{};
    for (unsigned t = 0; t < 4; ++t) {
        CUDA(cuMemAlloc(&tensors[t], cap.bufferAllocBytes[t]));
        if ((tensors[t] & 127u) != 0) throw std::runtime_error("device allocation is not 128-byte aligned");
        if (t == 3) continue;
        const std::size_t elems = (t == 0 ? rowsQ : rowsK) * kHeadDim;
        std::vector<std::uint16_t> host(elems);
        fillHostTensor(host, cap.batch, lengths[t], cap.heads, t);
        CUDA(cuMemcpyHtoD(tensors[t], host.data(), elems * 2));
    }
    CUdeviceptr lse{};
    CUDA(cuMemAlloc(&lse, cap.bufferAllocBytes[4]));
    alignas(64) std::array<unsigned char, kParamBytes> params{};
    std::memcpy(params.data(), cap.params, kParamBytes);
    std::array<unsigned, kParams> offsets{};
    for (unsigned i = 1; i < kParams; ++i) offsets[i] = offsets[i - 1] + kParamSize[i - 1];
    std::memcpy(params.data() + offsets[kLseParam], &lse, sizeof lse);
    // The four tensor maps. The capture holds each map's 128 bytes as written on the capture host, which has no B300
    // (../cta2-launch/check.py's encoder reproduces them); ../cta2-launch patches the live address into word 0 and checks the first 64
    // bytes against this driver's encoding of the same geometry. The first B300 run found them different at every
    // shape. CUtensorMap is opaque, defined only by the driver that encodes it, and a production launch on a B300 gets
    // this driver's encoding; so the launch uses this driver's map of the captured geometry (dims, strides, box, swizzle,
    // L2 promotion, OOB fill) unless TMAPS=captured, and every 64-bit word where the two differ is recorded, per map, in
    // checks.txt and bench.out. B's reference check then shows the maps address the tensors as the kernel expects.
    const char* tmapsEnv = std::getenv("TMAPS");
    const bool useCaptured = tmapsEnv && std::string(tmapsEnv) == "captured";
    if (tmapsEnv && !useCaptured && std::string(tmapsEnv) != "driver") throw std::runtime_error("TMAPS is driver or captured");
    bool tmapMatch = true;
    std::ostringstream tmapDiff;
    const char* mapName[4]{"Q", "K", "V", "O"};
    for (unsigned t = 0; t < 4; ++t) {
        unsigned char* slot = params.data() + offsets[kMapParam[t]];
        const std::uint64_t addrWord = (static_cast<std::uint64_t>(tensors[t]) >> 4) << 4;
        std::memcpy(slot, &addrWord, sizeof addrWord);
        CUtensorMap driverMap{};
        const cuuint64_t dims[4]{kHeadDim, lengths[t], cap.heads, cap.batch};
        const cuuint64_t strides[3]{std::uint64_t{cap.heads} * kHeadDim * 2, kHeadDim * 2,
                                    std::uint64_t{lengths[t]} * cap.heads * kHeadDim * 2};
        const cuuint32_t box[4]{cap.mapBox[t][0], cap.mapBox[t][1], cap.mapBox[t][2], cap.mapBox[t][3]};
        const cuuint32_t elemStrides[4]{1, 1, 1, 1};
        CUDA(cuTensorMapEncodeTiled(&driverMap, CU_TENSOR_MAP_DATA_TYPE_BFLOAT16, 4, reinterpret_cast<void*>(tensors[t]),
                                    dims, strides, box, elemStrides, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                    CU_TENSOR_MAP_SWIZZLE_128B, cap.mapL2[t], CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        for (unsigned w = 0; w < 16; ++w) {
            std::uint64_t a{}, b{};
            std::memcpy(&a, slot + 8 * w, 8);
            std::memcpy(&b, reinterpret_cast<const unsigned char*>(&driverMap) + 8 * w, 8);
            if (a == b) continue;
            if (w < 8) tmapMatch = false;
            tmapDiff << ' ' << mapName[t] << ".w" << w << ":captured=0x" << std::hex << a << ",driver=0x" << b << std::dec;
        }
        if (!useCaptured) std::memcpy(slot, &driverMap, sizeof driverMap);
    }
    checks << "tensor_maps: hw64_match=" << tmapMatch << " used=" << (useCaptured ? "captured" : "driver")
           << " differing_words:" << (tmapDiff.str().empty() ? " none" : tmapDiff.str()) << std::endl;
    std::cout << "tensor_maps hw64_match=" << tmapMatch << " used=" << (useCaptured ? "captured" : "driver")
              << " differing_words:" << (tmapDiff.str().empty() ? " none" : tmapDiff.str()) << std::endl;
    std::array<void*, kParams> args{};
    for (unsigned i = 0; i < kParams; ++i) args[i] = params.data() + offsets[i];

    CUlaunchAttribute attrs[3]{};  // as the captured launch: no programmatic serialization, cluster (2, 1, 1), not cooperative
    attrs[0].id = CU_LAUNCH_ATTRIBUTE_PROGRAMMATIC_STREAM_SERIALIZATION;
    attrs[0].value.programmaticStreamSerializationAllowed = 0;
    attrs[1].id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attrs[1].value.clusterDim.x = kCluster[0];
    attrs[1].value.clusterDim.y = kCluster[1];
    attrs[1].value.clusterDim.z = kCluster[2];
    attrs[2].id = CU_LAUNCH_ATTRIBUTE_COOPERATIVE;
    attrs[2].value.cooperative = 0;
    const auto configOf = [&](const Arm& arm) {
        CUlaunchConfig c{};
        c.gridDimX = cap.grid[0];
        c.gridDimY = cap.grid[1];
        c.gridDimZ = cap.grid[2];
        c.blockDimX = arm.threads;
        c.blockDimY = c.blockDimZ = 1;
        c.sharedMemBytes = kDynSharedBytes;
        c.hStream = gpu.stream;
        c.attrs = attrs;
        c.numAttrs = 3;
        return c;
    };
    std::cout << "shape=" << cap.name << " batch=" << cap.batch << " heads=" << cap.heads << " seqlen_q=" << cap.seqlenQ
              << " seqlen_k=" << cap.seqlenK << " grid=" << cap.grid[0] << 'x' << cap.grid[1] << 'x' << cap.grid[2]
              << " rounds=" << rounds << std::endl;

    std::vector<std::uint16_t> outO(rowsQ * kHeadDim), goldO;
    std::vector<std::uint32_t> outL(lseCount), goldL;
    const auto runOnce = [&](const Arm& arm) {
        CUDA(cuMemsetD16Async(tensors[3], 0xffff, cap.bufferAllocBytes[3] / 2, gpu.stream));
        CUDA(cuMemsetD32Async(lse, 0xffffffff, cap.bufferAllocBytes[4] / 4, gpu.stream));
        const CUlaunchConfig c = configOf(arm);
        CUDA(cuLaunchKernelEx(&c, arm.kernel, args.data(), nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(outO.data(), tensors[3], outO.size() * 2));
        CUDA(cuMemcpyDtoH(outL.data(), lse, outL.size() * 4));
    };
    int failed = 0;
    bool refOk = false;
    const auto checkAll = [&](const char* when) {
        for (const Arm& arm : arms) {
            runOnce(arm);
            double worstO, worstL;
            unsigned rows;
            const auto [bad, unwritten] = checkReference(cap, outO, outL, worstO, worstL, rows);
            std::ostringstream line;
            line << arm.name << ' ' << when << ": reference_rows=" << rows << " max_err_o=" << worstO
                 << " max_err_lse=" << worstL << " ref_failed=" << bad << " unwritten=" << unwritten;
            bool ok;
            if (arm.name == "B") {
                if (goldO.empty()) {
                    goldO = outO;
                    goldL = outL;
                }
                std::size_t dO = 0, dL = 0;
                for (std::size_t i = 0; i < outO.size(); ++i) dO += outO[i] != goldO[i];
                for (std::size_t i = 0; i < outL.size(); ++i) dL += outL[i] != goldL[i];
                refOk = bad == 0 && unwritten == 0;
                ok = refOk && dO == 0 && dL == 0;  // B again (after timing) against its first output
                line << " diff_O=" << dO << " diff_LSE=" << dL;
            } else {
                std::size_t dO = 0, dL = 0, outO_ = 0, outL_ = 0;
                for (std::size_t i = 0; i < outO.size(); ++i) {
                    if (outO[i] == goldO[i]) continue;
                    ++dO;
                    const double a = fromBf16(outO[i]), b = fromBf16(goldO[i]);
                    if (!(std::fabs(a - b) <= 0.02 + 0.02 * std::fabs(b))) ++outO_;
                }
                for (std::size_t i = 0; i < outL.size(); ++i) {
                    if (outL[i] == goldL[i]) continue;
                    ++dL;
                    float a, b;
                    std::memcpy(&a, &outL[i], 4);
                    std::memcpy(&b, &goldL[i], 4);
                    if (!(std::fabs(double(a) - b) <= 0.02 + 0.001 * std::fabs(double(b)))) ++outL_;
                }
                // W and G4 compile the softmax at 128 registers, so a within-tolerance match is a pass there; every
                // other arm edits synchronization only, and anything but bitwise equality is a stale stage or a race
                const bool bitwise = dO + dL == 0, near = outO_ == 0 && outL_ == 0;
                const bool replanned = arm.name == "W" || arm.name == "G4";
                ok = refOk && bad == 0 && unwritten == 0 && (bitwise || (replanned && near));
                line << " diff_O=" << dO << " diff_LSE=" << dL << " beyond_tolerance=" << outO_ + outL_ << " match="
                     << (bitwise ? "bitwise" : near ? "tolerance" : "none");
            }
            line << " ok=" << ok;
            if (!ok) ++failed;
            checks << line.str() << std::endl;
        }
    };
    checkAll("before timing");

    // samples of about 4 ms: L from B's median single-launch time over 11 launches
    const auto calSet = [&](std::uint64_t spin) { CUDA(cuMemcpyHtoD(calWords, &spin, 8)); };
    calSet(0);
    unsigned launches = 1;
    {
        Batch one(configOf(arms[0]), arms[0].kernel, args.data(), 1);
        std::vector<double> t;
        for (int i = 0; i < 11; ++i) t.push_back(one.measure(gpu, 1));
        std::nth_element(t.begin(), t.begin() + 5, t.end());
        launches = std::max(1u, std::min(4096u, unsigned(std::lround(4000.0 / t[5]))));
    }
    // the calibration: CAL's spin is 1% of B's median time per launch over 11 untimed samples, in cycles at the clock
    // thread 0 of CTA (0, 0, 0) saw over its whole run (clock64 over globaltimer) in five CAL launches with no spin,
    // each right after a batch of B (warm)
    double cyclesPerNs = 0;
    {
        Batch base(configOf(arms[0]), arms[0].kernel, args.data(), launches);
        std::vector<double> t, f;
        for (int i = 0; i < 11; ++i) t.push_back(base.measure(gpu, launches));
        std::nth_element(t.begin(), t.begin() + 5, t.end());
        const double us = t[5];
        const CUlaunchConfig c = configOf(arms[cal]);
        for (int i = 0; i < 5; ++i) {
            base.measure(gpu, launches);
            CUDA(cuLaunchKernelEx(&c, arms[cal].kernel, args.data(), nullptr));
            gpu.wait();
            std::array<std::uint64_t, 5> w{};
            CUDA(cuMemcpyDtoH(w.data(), calWords, 40));
            if (w[4] > w[2] && w[3] > w[1]) f.push_back(double(w[3] - w[1]) / double(w[4] - w[2]));
        }
        if (f.size() < 3) throw std::runtime_error("no clock reading from CAL's CTA (0, 0, 0)");
        std::sort(f.begin(), f.end());
        cyclesPerNs = f[f.size() / 2];
        const std::uint64_t spin = std::uint64_t(std::llround(0.01 * us * 1000.0 * cyclesPerNs));
        calSet(spin);
        std::cout << "calibration b_us=" << us << " cycles_per_ns=" << cyclesPerNs << " spin_cycles=" << spin
                  << " launches_per_sample=" << launches << std::endl;
    }

    {
        std::vector<std::unique_ptr<Batch>> batches;
        for (const Arm& arm : arms) batches.push_back(std::make_unique<Batch>(configOf(arm), arm.kernel, args.data(), launches));
        const std::size_t others = arms.size() - 1;
        auto timeRound = [&](unsigned round) {
            std::vector<std::size_t> order(others);
            for (std::size_t k = 0; k < others; ++k) order[k] = 1 + (k + round / 2) % others;
            std::vector<std::array<double, 2>> times(arms.size());  // {own, adjacent baseline}
            const bool even = round % 2 == 0;
            for (std::size_t k = 0; k < others; k += 2) {
                const std::size_t first = order[k], second = k + 1 < others ? order[k + 1] : 0;
                if (!second) {
                    if (!even) times[first][1] = batches[0]->measure(gpu, launches);
                    times[first][0] = batches[first]->measure(gpu, launches);
                    if (even) times[first][1] = batches[0]->measure(gpu, launches);
                    continue;
                }
                const std::size_t lead = even ? first : second, tail = even ? second : first;
                times[lead][0] = batches[lead]->measure(gpu, launches);
                times[lead][1] = batches[0]->measure(gpu, launches);
                times[tail][1] = batches[0]->measure(gpu, launches);
                times[tail][0] = batches[tail]->measure(gpu, launches);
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
    checkAll("after timing");
    for (const Arm& arm : arms) CUDA(cuModuleUnload(arm.module));
    CUDA(cuMemFree(lse));
    for (CUdeviceptr p : tensors) CUDA(cuMemFree(p));
    std::cout << "DONE failed_checks=" << failed << std::endl;
    return failed ? 4 : 0;
} catch (const std::exception& error) {
    std::cerr << "cta2-whole: " << error.what() << '\n';
    return 1;
}
