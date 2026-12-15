#include "driver.hpp"

#include <array>
#include <chrono>
#include <cstdint>
#include <map>

int main(int argc, char** argv) {
    if (argc != 8) {
        std::cerr << "usage: harness probe.ptx jit.cubin threads launches trials site timed\n";
        return 2;
    }
    const unsigned threads = std::stoul(argv[3]), launches = std::stoul(argv[4]), trials = std::stoul(argv[5]);
    const bool pair = std::string(argv[6]) == "1", timed = std::string(argv[7]) == "1";
    if (threads < 64 || threads > 512 || threads % 32 || launches < 1 || launches > 4096 || trials < 1 || trials > 4096)
        return 2;

    const Device gpu;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    int optIn{}, perSm{}, staticBytes{}, reserved{};
    CUDA(cuDeviceGetAttribute(&optIn, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, gpu.dev));
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
    CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
    const int dynamicBytes = optIn - staticBytes;
    if (dynamicBytes < 0 || 2 * (staticBytes + dynamicBytes + reserved) <= perSm) {
        std::cerr << "Setup cannot enforce one CTA per SM: static=" << staticBytes << " opt_in=" << optIn
                  << " per_sm=" << perSm << '\n';
        return 2;
    }
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamicBytes));
    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = 2;
    attr.value.clusterDim.y = attr.value.clusterDim.z = 1;
    CUlaunchConfig cfg{};
    cfg.gridDimX = 2 * (gpu.sms / 2);
    cfg.gridDimY = cfg.gridDimZ = 1;
    cfg.blockDimX = threads;
    cfg.blockDimY = cfg.blockDimZ = 1;
    cfg.sharedMemBytes = dynamicBytes;
    cfg.hStream = gpu.stream;
    cfg.attrs = &attr;
    cfg.numAttrs = 1;
    int capacity{};
    const CUresult occupancy = cuOccupancyMaxActiveClusters(&capacity, probe, &cfg);
    std::cout << "grid=" << cfg.gridDimX << " threads=" << threads << " trials_per_cta=" << trials
              << " static_shared=" << staticBytes << " dynamic_shared=" << dynamicBytes
              << " occupancy_rc=" << occupancy << " api_clusters=" << capacity << std::endl;

    using Record = std::array<std::uint32_t, 8>;
    const std::size_t records = std::size_t(cfg.gridDimX) * trials;
    std::vector<Record> rows(records);
    CUdeviceptr out{}, x{};
    CUDA(cuMemAlloc(&out, records * sizeof(Record)));
    CUDA(cuMemAlloc(&x, (records + 4) * 16));
    unsigned one = 1;
    void* args[]{&out, &x, &one};

    // class of the copied bytes: X before the writer's store, after it, the destination never written, other
    auto classOf = [](std::uint32_t word) {
        return word == 0x11111111u ? 0 : word == 0x22222222u ? 1 : word == 0x33333333u ? 2 : 3;
    };
    std::uint64_t total = 0, valid = 0, noQuery = 0, notDrained = 0, noWriter = 0, writerTimeout = 0, sameSm = 0;
    std::uint64_t joint[2][4]{};
    std::map<int, std::array<std::uint64_t, 3>> bins;
    std::uint64_t holds[2][8]{};  // cycles from the query's clock to the answer, by answer: < 256 << k, last open
    const auto begin = std::chrono::steady_clock::now();
    unsigned ran = 0;
    for (unsigned launch = 0; launch < launches; ++launch) {
        if (std::chrono::steady_clock::now() - begin > std::chrono::seconds(10)) break;
        ++ran;
        CUDA(cuMemsetD32Async(out, 0, records * sizeof(Record) / 4, gpu.stream));
        CUDA(cuMemsetD8Async(x, 0x11, (records + 4) * 16, gpu.stream));
        CUDA(cuLaunchKernelEx(&cfg, probe, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, records * sizeof(Record)));
        for (std::size_t r = 0; r < records; ++r) {
            const auto& row = rows[r];
            if (pair && (r / trials) % 2) continue;  // rank 1's slots: its trials are recorded under rank 0's
            ++total;
            const bool ranQ = row[0] & 4, drained = row[0] & 2, ranW = row[2] & 2, waited = row[2] & 1;
            noQuery += !ranQ;
            notDrained += ranQ && !drained;
            noWriter += !ranW;
            writerTimeout += ranW && !waited;
            if (!ranQ || !drained || !ranW || !waited) continue;
            if (pair && (row[0] >> 16) == (row[2] >> 16)) {
                ++sameSm;
                continue;
            }
            ++valid;
            const int answer = row[0] & 1, kind = classOf(row[1]);
            ++joint[answer][kind];
            int k = 0;
            while (k < 7 && row[6] >= (256u << k)) ++k;
            ++holds[answer][k];
            if (timed) {
                const int offset = static_cast<std::int32_t>(row[4] - row[3]);
                auto& bin = bins[offset >= 0 ? offset / 256 * 256 : -((-offset + 255) / 256) * 256];
                ++bin[0];
                bin[1] += answer;
                bin[2] += answer && kind == 0;
            }
        }
        if (!valid) {
            std::cerr << "No valid trial in the first launch\n";
            break;
        }
    }
    std::cout << "launches=" << ran << " trials=" << total << " valid=" << valid << " no_query=" << noQuery << " not_drained=" << notDrained
              << " no_writer=" << noWriter << " writer_timeout=" << writerTimeout << " same_sm=" << sameSm << '\n';
    const char* names[]{"old", "new", "unwritten", "other"};
    for (int answer = 1; answer >= 0; --answer) {
        std::cout << (answer ? "true" : "false");
        for (int kind = 0; kind < 4; ++kind) std::cout << ' ' << names[kind] << '=' << joint[answer][kind];
        std::cout << '\n';
    }
    for (int answer = 1; answer >= 0; --answer) {
        std::cout << (answer ? "hold_true" : "hold_false");
        for (int k = 0; k < 8; ++k) std::cout << (k < 7 ? " <" : " >=") << (256u << (k < 7 ? k : 6)) << '=' << holds[answer][k];
        std::cout << '\n';
    }
    for (const auto& [start, bin] : bins)
        std::cout << "offset=" << start << " valid=" << bin[0] << " true=" << bin[1] << " true_old=" << bin[2] << '\n';
    CUDA(cuMemFree(x));
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return 0;
}
