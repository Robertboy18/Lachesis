#include "launch.hpp"

#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

#ifndef GLUON_CPU_ONLY
#include <cuda.h>
#endif

namespace {

constexpr std::size_t aWords = 64 * 128, bWords = 128 * 64, cWords = 64 * 64;
constexpr std::uint16_t sentinel = 0x7e00;
using Inputs = std::array<std::uint8_t, 2 * (aWords + bWords)>;
using Output = std::array<std::uint8_t, 2 * cWords>;
static_assert(witness::sizes[0] == 2 * aWords && witness::sizes[1] == 2 * bWords &&
              witness::sizes[2] == 2 * cWords);

template <std::size_t Size>
bool readRecord(std::istream& in, std::array<std::uint8_t, Size>& record, const char* label) {
    in.read(reinterpret_cast<char*>(record.data()), record.size());
    if (in.gcount() == 0 && in.eof()) return false;
    if (!in) throw std::runtime_error(std::string("truncated or unreadable ") + label);
    return true;
}

#ifdef GLUON_CPU_ONLY
void checkFiles(const char* inputPath, const char* modelPath) {
    std::ifstream input(inputPath, std::ios::binary), model(modelPath, std::ios::binary);
    if (!input || !model) throw std::runtime_error("cannot open A/B or expected C file");

    Inputs ab;
    Output c;
    std::size_t records = 0, nonfinite = 0;
    while (readRecord(input, ab, "A/B record")) {
        if (!readRecord(model, c, "expected C record")) {
            throw std::runtime_error("missing expected C record");
        }
        for (std::size_t k = 0; k < c.size(); k += 2) {
            unsigned word = c[k] | (static_cast<unsigned>(c[k + 1]) << 8);
            if (word == sentinel) throw std::runtime_error("sentinel in expected output");
            nonfinite += (word & 0x7c00) == 0x7c00;
        }
        ++records;
    }
    if (records == 0 || readRecord(model, c, "expected C record")) {
        throw std::runtime_error("unexpected record count");
    }
    std::cout << "host_check=PASS records=" << records << " model_nonfinite_cells=" << nonfinite << '\n';
}
#else
void check(CUresult rc, const char* expression) {
    if (rc == CUDA_SUCCESS) return;
    const char* name = nullptr;
    const char* message = nullptr;
    cuGetErrorName(rc, &name);
    cuGetErrorString(rc, &message);
    throw std::runtime_error(std::string(expression) + ": " +
                             (name ? name : "unknown CUDA error") + " (" +
                             (message ? message : "no description") + ")");
}
#define CUDA(expr) check((expr), #expr)

struct DeviceContext {
    CUcontext value = nullptr;
    CUdevice device;
    ~DeviceContext() { if (value) cuDevicePrimaryCtxRelease(device); }
};

struct Module {
    CUmodule value = nullptr;
    ~Module() { if (value) cuModuleUnload(value); }
};

struct Buffers {
    std::array<CUdeviceptr, 5> ptr = {};
    ~Buffers() {
        for (auto p : ptr) if (p) cuMemFree(p);
    }
};

void launchCases(const char* inputPath, const char* cubin, const char* actualPath) {
    std::ifstream input(inputPath, std::ios::binary);
    if (!input) throw std::runtime_error("cannot open A/B file");

    CUDA(cuInit(0));
    CUdevice device;
    CUDA(cuDeviceGet(&device, 0));
    int major, minor, driver;
    char name[128], bus[32];
    CUDA(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, device));
    CUDA(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, device));
    CUDA(cuDeviceGetName(name, sizeof(name), device));
    CUDA(cuDeviceGetPCIBusId(bus, sizeof(bus), device));
    CUDA(cuDriverGetVersion(&driver));
    std::cout << "device=" << name << " cc=" << major << '.' << minor
              << " pci=" << bus << " driver_api=" << driver << std::endl;
    if (major != 10 || minor != 3 || std::string(name).find("B300") == std::string::npos) {
        throw std::runtime_error("visible CUDA device 0 must be a B300");
    }

    DeviceContext context{nullptr, device};
    CUDA(cuDevicePrimaryCtxRetain(&context.value, device));
    CUDA(cuCtxSetCurrent(context.value));
    Module module;
    CUDA(cuModuleLoad(&module.value, cubin));
    CUfunction kernel;
    CUDA(cuModuleGetFunction(&kernel, module.value, witness::entry));

    Buffers buffers;
    for (std::size_t p = 0; p < buffers.ptr.size(); ++p) {
        CUDA(cuMemAlloc(&buffers.ptr[p], witness::sizes[p]));
        if (buffers.ptr[p] % witness::alignments[p] != 0) {
            throw std::runtime_error("allocated pointer violates witness alignment");
        }
    }
    auto& [a, b, c, scratch0, scratch1] = buffers.ptr;
    CUDA(cuMemsetD8(scratch0, 0, witness::sizes[3]));
    CUDA(cuMemsetD8(scratch1, 0, witness::sizes[4]));

    static_assert(sizeof(CUtensorMap) == 128);
    alignas(64) std::array<CUtensorMap, 3> maps{};
    for (std::size_t p = 0; p < maps.size(); ++p) {
        const auto& spec = witness::maps[p];
        const cuuint64_t dims[] = {spec.dims[0], spec.dims[1]};
        const cuuint64_t strides[] = {spec.stride};
        const cuuint32_t box[] = {spec.box[0], spec.box[1]};
        const cuuint32_t elementStrides[] = {spec.elementStrides[0], spec.elementStrides[1]};
        CUDA(cuTensorMapEncodeTiled(
            &maps[p], CU_TENSOR_MAP_DATA_TYPE_FLOAT16, 2,
            reinterpret_cast<void*>(buffers.ptr[p]), dims, strides, box, elementStrides,
            CU_TENSOR_MAP_INTERLEAVE_NONE,
            CU_TENSOR_MAP_SWIZZLE_128B, CU_TENSOR_MAP_L2_PROMOTION_NONE,
            CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    }

    auto narrow = witness::narrow;
    auto wide = witness::wide;
    void* args[] = {
        &maps[0], &narrow[0], &narrow[1], &wide[0], &wide[1],
        &maps[1], &narrow[2], &narrow[3], &wide[2], &wide[3],
        &maps[2], &narrow[4], &narrow[5], &wide[4], &wide[5],
        &scratch0, &scratch1
    };

    CUlaunchAttribute cluster{};
    cluster.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    cluster.value.clusterDim.x = witness::cluster[0];
    cluster.value.clusterDim.y = witness::cluster[1];
    cluster.value.clusterDim.z = witness::cluster[2];
    CUlaunchConfig config{};
    config.gridDimX = witness::grid[0];
    config.gridDimY = witness::grid[1];
    config.gridDimZ = witness::grid[2];
    config.blockDimX = witness::block[0];
    config.blockDimY = witness::block[1];
    config.blockDimZ = witness::block[2];
    config.sharedMemBytes = witness::shared;
    config.attrs = &cluster;
    config.numAttrs = 1;

    std::ofstream output(actualPath, std::ios::binary);
    if (!output) throw std::runtime_error("cannot open actual C file");
    Inputs ab;
    Output words;
    std::size_t records = 0;
    while (readRecord(input, ab, "A/B record")) {
        try {
            CUDA(cuMemcpyHtoD(a, ab.data(), 2 * aWords));
            CUDA(cuMemcpyHtoD(b, ab.data() + 2 * aWords, 2 * bWords));
            CUDA(cuMemsetD16(c, sentinel, cWords));
            CUDA(cuLaunchKernelEx(&config, kernel, args, nullptr));
            CUDA(cuCtxSynchronize());
            CUDA(cuMemcpyDtoH(words.data(), c, words.size()));
        } catch (const std::exception& err) {
            throw std::runtime_error("launch record " + std::to_string(records) + ": " + err.what());
        }
        output.write(reinterpret_cast<const char*>(words.data()), words.size()).flush();
        if (!output) throw std::runtime_error("cannot write actual C record");
        ++records;
    }
    if (records == 0) throw std::runtime_error("empty A/B file");
    std::cout << "launches=" << records << '\n';
}
#endif

} // namespace

int main(int argc, char** argv) {
    try {
#ifdef GLUON_CPU_ONLY
        if (argc != 3) throw std::runtime_error("usage: harness INPUTS MODEL");
        checkFiles(argv[1], argv[2]);
#else
        if (argc != 4) throw std::runtime_error("usage: harness INPUTS CUBIN ACTUAL");
        launchCases(argv[1], argv[2], argv[3]);
#endif
        return 0;
    } catch (const std::exception& err) {
        std::cerr << "gluon-chain: " << err.what() << '\n';
        return 1;
    }
}
