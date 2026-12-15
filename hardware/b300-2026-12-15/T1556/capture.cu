#include <cuda_runtime.h>

#include <cerrno>
#include <cinttypes>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>

constexpr uint32_t threads = 256;
constexpr uint32_t batch = 1u << 25;
constexpr uint64_t inputs = 1ull << 32;
constexpr size_t batchBytes = size_t{batch} * sizeof(uint32_t);
static_assert(batch % threads == 0 && inputs % batch == 0);

extern "C" __global__ void capture(uint32_t base, uint32_t* words) {
    const uint32_t offset = blockIdx.x * blockDim.x + threadIdx.x;
    const float x = __uint_as_float(base + offset);
    float result;
    asm volatile("tanh.approx.f32 %0, %1;" : "=f"(result) : "f"(x));
    words[offset] = __float_as_uint(result);
}

static void check(cudaError_t error, const char* operation) {
    if (error != cudaSuccess) {
        std::fprintf(stderr, "%s: %s\n", operation, cudaGetErrorString(error));
        std::exit(EXIT_FAILURE);
    }
}

static void ioError(const char* operation) {
    std::fprintf(stderr, "%s: %s\n", operation, std::strerror(errno));
    std::exit(EXIT_FAILURE);
}

int main(int argc, char** argv) {
    if (argc != 3 || (std::strcmp(argv[1], "1") && std::strcmp(argv[1], "2"))) {
        std::fprintf(stderr, "usage: capture PASS(1|2) OUTPUT\n");
        return EXIT_FAILURE;
    }

    int count = 0;
    check(cudaGetDeviceCount(&count), "cudaGetDeviceCount");
    cudaDeviceProp properties{};
    if (count != 1) {
        std::fprintf(stderr, "expected one visible GPU, found %d\n", count);
        return EXIT_FAILURE;
    }
    check(cudaGetDeviceProperties(&properties, 0), "cudaGetDeviceProperties");
    if (properties.major != 10 || properties.minor != 3 ||
        std::strstr(properties.name, "B300") == nullptr) {
        std::fprintf(stderr, "expected a B300, found %s (cc %d.%d)\n",
                     properties.name, properties.major, properties.minor);
        return EXIT_FAILURE;
    }
    char pci[32];
    int driver = 0;
    check(cudaDeviceGetPCIBusId(pci, sizeof pci, 0), "cudaDeviceGetPCIBusId");
    check(cudaDriverGetVersion(&driver), "cudaDriverGetVersion");
    std::printf("pass=%s device=%s pci=%s driver_api=%d batch_words=%" PRIu32 "\n",
                argv[1], properties.name, pci, driver, batch);
    std::fflush(stdout);

    FILE* output = std::fopen(argv[2], "wbx");
    if (!output) ioError("open capture output");
    uint32_t* gpu = nullptr;
    uint32_t* host = nullptr;
    check(cudaMalloc(&gpu, batchBytes), "cudaMalloc");
    check(cudaMallocHost(&host, batchBytes), "cudaMallocHost");
    const int prefill = argv[1][0] == '1' ? 0xaa : 0x55;
    const auto started = std::chrono::steady_clock::now();
    for (uint64_t base = 0; base < inputs; base += batch) {
        check(cudaMemset(gpu, prefill, batchBytes), "prefill");
        capture<<<batch / threads, threads>>>(static_cast<uint32_t>(base), gpu);
        check(cudaGetLastError(), "capture launch");
        check(cudaMemcpy(host, gpu, batchBytes, cudaMemcpyDeviceToHost), "read capture");
        if (std::fwrite(host, sizeof(uint32_t), batch, output) != batch)
            ioError("write capture");
    }
    if (std::fclose(output)) ioError("close capture");
    check(cudaFreeHost(host), "cudaFreeHost");
    check(cudaFree(gpu), "cudaFree");
    const std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - started;
    std::printf("captured_words=%" PRIu64 " bytes=%" PRIu64 " seconds=%.3f\n",
                inputs, inputs * sizeof(uint32_t), elapsed.count());
}
