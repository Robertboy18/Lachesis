#include "driver.hpp"

#include <array>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <map>

int main(int argc, char** argv) {
    const std::string option = argc == 7 ? argv[6] : "";
    if (argc != 6 && option != "tensor" && option != "mapped" && option != "tmem") {
        std::cerr << "usage: harness probe.ptx jit.cubin blocks threads launches [tensor|mapped|tmem]\n";
        return 2;
    }
    int blocks = std::stoi(argv[3]);
    const int threads = std::stoi(argv[4]);
    const int launches = std::stoi(argv[5]);
    if (blocks < 0 || blocks > 512 || (blocks == 0 && option != "tmem") || threads < 32 || threads > 1024 ||
        launches < 1 || launches > 512) return 2;

    const Device gpu;
    if (!blocks) blocks = 2 * gpu.sms;
    if (blocks > 512) return 2;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    using Row = std::array<std::uint32_t, 4>;
    std::vector<Row> rows(blocks);
    std::map<Row, unsigned> counts;
    const auto bytes = rows.size() * sizeof(Row);
    CUdeviceptr result{}, payload{}, descriptor{};
    void* hostResult = nullptr;
    if (option == "mapped") {
        CUDA(cuMemHostAlloc(&hostResult, bytes, CU_MEMHOSTALLOC_DEVICEMAP));
        CUDA(cuMemHostGetDevicePointer(&result, hostResult, 0));
    } else {
        CUDA(cuMemAlloc(&result, bytes));
    }
    CUDA(cuMemAlloc(&payload, 16));
    CUDA(cuMemsetD8(payload, 0x5a, 16));
    constexpr int arenaBytes = 4096 * 16;
    unsigned dynamicBytes = 0;
    if (option == "tensor") {
        CUtensorMap map{};
        const cuuint64_t extent[]{16}, pitch[]{16};
        const cuuint32_t box[]{16}, strides[]{1};
        CUDA(cuTensorMapEncodeTiled(&map, CU_TENSOR_MAP_DATA_TYPE_UINT8, 1,
                                    reinterpret_cast<void*>(payload), extent, pitch, box, strides,
                                    CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
                                    CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
        CUDA(cuMemAlloc(&descriptor, sizeof map));
        CUDA(cuMemcpyHtoD(descriptor, &map, sizeof map));
    } else if (option == "tmem") {
        int perSm{};
        CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
        dynamicBytes = perSm / 3 + 1024;
        CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamicBytes));
        CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100));
        int staticBytes{}, reserved{}, residents{};
        CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
        CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
        CUDA(cuOccupancyMaxActiveBlocksPerMultiprocessor(&residents, probe, threads, dynamicBytes));
        const long footprint = (dynamicBytes + staticBytes + 127L) / 128 * 128 + reserved;
        std::cout << "dynamic_shared_bytes=" << dynamicBytes << " static_shared_bytes=" << staticBytes
                  << " reserved_shared_bytes=" << reserved << " cta_footprint=" << footprint
                  << " shared_per_sm=" << perSm << " predicted_ctas_per_sm=" << residents << '\n';
        if (2 * footprint > perSm || 3 * footprint <= perSm) return 2;
        CUDA(cuMemAlloc(&descriptor, arenaBytes));
    }
    void* args[]{&result, &payload, &descriptor};
    for (int launch = 0; launch < launches; ++launch) {
        if (option == "tmem") CUDA(cuMemsetD32Async(descriptor, 0, arenaBytes / 4, gpu.stream));
        if (hostResult) {
            std::memset(hostResult, 0xff, bytes);
        } else {
            CUDA(cuMemsetD32Async(result, 0xffffffff, 4 * blocks, gpu.stream));
        }
        CUDA(cuLaunchKernel(probe, blocks, 1, 1, threads, 1, 1, dynamicBytes, gpu.stream, args, nullptr));
        gpu.wait(static_cast<const unsigned*>(hostResult));
        if (hostResult) {
            std::memcpy(rows.data(), hostResult, bytes);
        } else {
            CUDA(cuMemcpyDtoH(rows.data(), result, bytes));
        }
        for (const auto& row : rows) ++counts[row];
    }
    if (descriptor) CUDA(cuMemFree(descriptor));
    for (const auto& [row, count] : counts) {
        std::cout << "result" << std::hex << std::setfill('0');
        for (auto word : row) std::cout << " " << std::setw(8) << word;
        std::cout << std::dec << " count=" << count << '\n';
    }
    CUDA(cuMemFree(payload));
    if (hostResult) {
        CUDA(cuMemFreeHost(hostResult));
    } else {
        CUDA(cuMemFree(result));
    }
    CUDA(cuModuleUnload(module));
    return 0;
}
