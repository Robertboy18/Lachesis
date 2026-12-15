#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <limits>

int main(int argc, char** argv) {
    if (argc != 6) {
        std::cerr << "usage: harness probe.ptx jit.cubin cluster_size repetitions budget_ns\n";
        return 2;
    }
    const unsigned size = std::stoul(argv[3]);
    const unsigned reps = std::stoul(argv[4]);
    std::uint64_t budget = std::stoull(argv[5]);
    if (size < 1 || size > 16 || reps < 1 || reps > 25 || budget < 100000 || budget > 20000000) return 2;

    const Device gpu;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    int optIn{}, perSm{};
    CUDA(cuDeviceGetAttribute(&optIn, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, gpu.dev));
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    const int shmem = optIn - 1024;
    if (shmem <= perSm / 2) {
        std::cerr << "Setup cannot enforce one CTA per SM: dynamic=" << shmem << " max_per_sm=" << perSm << '\n';
        return 2;
    }
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, shmem));
    if (std::getenv("ALLOW_NONPORTABLE")) {
        CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_NON_PORTABLE_CLUSTER_SIZE_ALLOWED, 1));
    }
    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = size;
    attr.value.clusterDim.y = attr.value.clusterDim.z = 1;
    CUlaunchConfig cfg{};
    cfg.gridDimX = size * (2 * gpu.sms / size);
    cfg.gridDimY = cfg.gridDimZ = 1;
    cfg.blockDimX = 128;
    cfg.blockDimY = cfg.blockDimZ = 1;
    cfg.sharedMemBytes = shmem;
    cfg.hStream = gpu.stream;
    cfg.attrs = &attr;
    cfg.numAttrs = 1;

    int capacity{};
    const CUresult occupancy = cuOccupancyMaxActiveClusters(&capacity, probe, &cfg);
    std::cout << "cluster_size=" << size << " occupancy_rc=" << occupancy << " K=" << capacity
              << " shared_bytes_per_cta=" << shmem << " budget_ns=" << budget << std::endl;
    using Row = std::array<std::uint64_t, 2>;
    const unsigned waveCtas = cfg.gridDimX;
    std::vector<Row> rows(waveCtas + size);
    CUdeviceptr result{}, counter{};
    CUDA(cuMemAlloc(&result, rows.size() * sizeof(Row)));
    CUDA(cuMemAlloc(&counter, sizeof(unsigned)));
    for (unsigned mode = 0; mode != 3; ++mode) {
        if (mode && (occupancy != CUDA_SUCCESS || capacity < 1 || capacity > gpu.sms / static_cast<int>(size))) {
            std::cout << "No usable occupancy result; skipping fitting and overfull rows\n";
            break;
        }
        unsigned clusters = mode == 0 ? waveCtas / size : capacity + mode - 1;
        cfg.gridDimX = clusters * size;
        const unsigned bytes = cfg.gridDimX * sizeof(Row);
        void* args[]{&result, &counter, &budget, &clusters, &mode};
        for (unsigned rep = 0; rep < reps; ++rep) {
            CUDA(cuMemsetD32Async(result, 0xffffffff, bytes / sizeof(unsigned), gpu.stream));
            CUDA(cuMemsetD32Async(counter, 0, 1, gpu.stream));
            CUDA(cuLaunchKernelEx(&cfg, probe, args, nullptr));
            gpu.wait();
            CUDA(cuMemcpyDtoH(rows.data(), result, bytes));
            std::cout << "mode=" << mode << " rep=" << rep << " clusters=" << clusters;
            if (mode == 0) {
                auto firstEnd = std::numeric_limits<std::uint64_t>::max();
                for (unsigned cta = 0; cta < cfg.gridDimX; ++cta) firstEnd = std::min(firstEnd, rows[cta][1]);
                unsigned firstWave = 0, full = 0, missing = 0;
                for (unsigned cluster = 0; cluster < clusters; ++cluster) {
                    unsigned live = 0;
                    for (unsigned rank = 0; rank < size; ++rank) {
                        const auto& row = rows[cluster * size + rank];
                        live += row[0] < firstEnd;
                        missing += row[1] == std::numeric_limits<std::uint64_t>::max();
                    }
                    firstWave += live;
                    full += live == size;
                }
                std::cout << " first_wave_ctas=" << firstWave << " first_wave_full_clusters=" << full
                          << " missing=" << missing;
            } else {
                unsigned timeouts = 0, missing = 0, finished = 0;
                for (unsigned cluster = 0; cluster < clusters; ++cluster) {
                    const auto flag = static_cast<std::uint32_t>(rows[cluster * size][0]);
                    timeouts += flag == 0;
                    finished += flag == 1;
                    missing += flag > 1;
                }
                std::cout << " fit=" << finished << " timeout=" << timeouts << " missing=" << missing;
            }
            std::cout << std::endl;
        }
    }
    CUDA(cuMemFree(counter));
    CUDA(cuMemFree(result));
    CUDA(cuModuleUnload(module));
}
