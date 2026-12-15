#include "../common/driver.hpp"

#include <array>
#include <cmath>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <stdexcept>

struct Map {
    std::size_t bytes, offset;
    unsigned pattern;
    CUtensorMapDataType type;
    CUtensorMapSwizzle swizzle;
    cuuint64_t dims[3], strides[2];
    cuuint32_t box[3], elemStrides[3];
};

struct Witness {
    const char *entry, *name;
    unsigned grid[3], block[3], shared;
    Map maps[4];
};

#include "witness.hpp"

struct Batch {
    CUgraphExec exec{};
    CUevent begin{}, end{};

    Batch(const CUlaunchConfig& config, CUfunction kernel, void** args, unsigned launches) {
        CUDA(cuEventCreate(&begin, CU_EVENT_DEFAULT));
        CUDA(cuEventCreate(&end, CU_EVENT_DEFAULT));
        CUDA(cuStreamBeginCapture(config.hStream, CU_STREAM_CAPTURE_MODE_THREAD_LOCAL));
        CUDA(cuEventRecordWithFlags(begin, config.hStream, CU_EVENT_RECORD_EXTERNAL));
        for (unsigned launch = 0; launch < launches; ++launch) {
            CUDA(cuLaunchKernelEx(&config, kernel, args, nullptr));
        }
        CUDA(cuEventRecordWithFlags(end, config.hStream, CU_EVENT_RECORD_EXTERNAL));
        CUgraph graph{};
        CUDA(cuStreamEndCapture(config.hStream, &graph));
        CUDA(cuGraphInstantiateWithFlags(&exec, graph, 0));
        CUDA(cuGraphDestroy(graph));
    }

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

int main(int argc, char** argv) try {
    if (argc != 8 || (std::string(argv[1]) != "stock" && std::string(argv[1]) != "twin")) {
        throw std::runtime_error("usage: bench stock|twin baseline.cubin edited.cubin params csv rounds launches");
    }
    const Witness& witness = std::string(argv[1]) == "stock" ? stock : twin;
    const unsigned rounds = std::stoul(argv[6]), launches = std::stoul(argv[7]);
    alignas(128) std::array<unsigned char, 2048> params{};
    std::ifstream input(argv[4], std::ios::binary);
    if (!input.read(reinterpret_cast<char*>(params.data()), params.size()) || input.peek() != EOF) {
        throw std::runtime_error("expected a single 2048-byte witness parameter block");
    }

    const Device gpu;
    int major{}, minor{};
    CUDA(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, gpu.dev));
    if (major != 10 || minor != 3 || gpu.sms != 148) {
        throw std::runtime_error("timing requires the witness device (compute capability 10.3, 148 visible SMs)");
    }
    char bus[32]{};
    CUDA(cuDeviceGetPCIBusId(bus, sizeof bus, gpu.dev));
    std::cout << "witness=" << witness.name << " pci_bus_id=" << bus << " rounds=" << rounds
              << " launches_per_batch=" << launches << '\n';
    std::array<CUdeviceptr, 4> buffers{};
    for (std::size_t index = 0; index < buffers.size(); ++index) {
        const Map& spec = witness.maps[index];
        CUdeviceptr& buffer = buffers[index];
        CUDA(cuMemAlloc(&buffer, spec.bytes));
        CUDA(cuMemsetD32Async(buffer, spec.pattern, spec.bytes / 4, gpu.stream));
        CUtensorMap map{};
        static_assert(sizeof map == 128);
        CUDA(cuTensorMapEncodeTiled(&map, spec.type, 3, reinterpret_cast<void*>(buffer),
                                    spec.dims, spec.strides, spec.box, spec.elemStrides,
                                    CU_TENSOR_MAP_INTERLEAVE_NONE, spec.swizzle,
                                    CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        std::memcpy(params.data() + spec.offset, &map, sizeof map);
    }

    CUlaunchAttribute cluster{};
    cluster.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    cluster.value.clusterDim.x = cluster.value.clusterDim.y = cluster.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = witness.grid[0];
    config.gridDimY = witness.grid[1];
    config.gridDimZ = witness.grid[2];
    config.blockDimX = witness.block[0];
    config.blockDimY = witness.block[1];
    config.blockDimZ = witness.block[2];
    config.sharedMemBytes = witness.shared;
    config.hStream = gpu.stream;
    config.attrs = &cluster;
    config.numAttrs = 1;

    // The arms: the baseline, the edited arm, and the baseline cubin loaded again as its own module, the A/A control's
    // arm, so that switching to it costs what switching to the edited module does.
    const char* const cubins[]{argv[2], argv[3], argv[2]};
    std::array<CUmodule, 3> modules{};
    std::array<CUfunction, 3> kernels{};
    void* args[]{params.data()};
    std::vector<std::uint32_t> output(witness.maps[3].bytes / 4);
    auto poison = [&] { CUDA(cuMemsetD32Async(buffers[3], 0x7fc00000, output.size(), gpu.stream)); };
    auto checkOutput = [&] {
        CUDA(cuMemcpyDtoH(output.data(), buffers[3], witness.maps[3].bytes));
        for (std::size_t index = 0; index < output.size(); ++index) {
            if (output[index] != witness.maps[2].pattern) {
                throw std::runtime_error("D != C at element " + std::to_string(index));
            }
        }
    };
    for (std::size_t arm = 0; arm < kernels.size(); ++arm) {
        CUDA(cuModuleLoad(&modules[arm], cubins[arm]));
        CUDA(cuModuleGetFunction(&kernels[arm], modules[arm], witness.entry));
        CUDA(cuFuncSetAttribute(kernels[arm], CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, witness.shared));
        poison();
        CUDA(cuLaunchKernelEx(&config, kernels[arm], args, nullptr));
        gpu.wait();
        checkOutput();
    }

    {
        const Batch base(config, kernels[0], args, launches), edit(config, kernels[1], args, launches),
            reload(config, kernels[2], args, launches);
        for (const Batch* batch : {&base, &edit, &reload}) {
            poison();
            batch->measure(gpu, launches);
            checkOutput();
        }
        // One round times E B B R on even rounds and R B B E on odd ones (E edited, B baseline, R reload), pairing E and
        // R each with its adjacent B: {baseline, edited, aa_baseline, aa_reload}. Over two rounds each arm comes first in
        // its pair once and last once, and follows its own module once and another once; E and R trade places, so a
        // cost of switching modules or a steady drift weighs on A/A as on E/B.
        auto timeRound = [&](unsigned round) {
            const bool even = round % 2 == 0;
            const double first = (even ? edit : reload).measure(gpu, launches);
            const double inner = base.measure(gpu, launches);
            const double outer = base.measure(gpu, launches);
            const double last = (even ? reload : edit).measure(gpu, launches);
            return even ? std::array<double, 4>{inner, first, outer, last} : std::array<double, 4>{outer, last, inner, first};
        };
        // Warm-up: untimed rounds in the same order, whole pairs of rounds for at least a second.
        unsigned warm = 0;
        for (const auto start = std::chrono::steady_clock::now();
             warm % 2 || std::chrono::steady_clock::now() - start < std::chrono::seconds(1); ++warm) {
            timeRound(warm);
        }
        std::cout << "warmup_rounds=" << warm << '\n';
        std::ofstream samples(argv[5]);
        samples << "round,baseline_us,edited_us,aa_baseline_us,aa_reload_us\n" << std::setprecision(10);
        // The timed rounds' span in seconds since the epoch, for price.py to pick go.sh's GPU samples taken during them.
        const auto now = [] {
            return std::chrono::duration<double>(std::chrono::system_clock::now().time_since_epoch()).count();
        };
        std::cout << std::fixed << std::setprecision(3) << "timed_from=" << now() << '\n';
        for (unsigned round = 0; round < rounds; ++round) {
            const std::array<double, 4> times = timeRound(round);
            samples << round << ',' << times[0] << ',' << times[1] << ',' << times[2] << ',' << times[3] << std::endl;
            if (!samples) throw std::runtime_error("could not write timing samples");
        }
        std::cout << "timed_to=" << now() << '\n';
    }
    for (auto module : modules) CUDA(cuModuleUnload(module));
    for (auto buffer : buffers) CUDA(cuMemFree(buffer));
    return 0;
} catch (const std::exception& error) {
    std::cerr << "e-reacquire: " << error.what() << '\n';
    return 1;
}
