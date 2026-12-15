// blindrun: runs generated PTX litmus programs, each a cubin with entries `zero(launch)`, `test(launch, seed)` and
// `check(launch)` and a global `cnt[8]` of u64 counters. It knows nothing else about them.
//
// Usage: blindrun MANIFEST [--start K] [--only NAME]
// MANIFEST: one program per line, tab-separated: name cubin grid block cluster launches timeout_ms seed; `#` lines skipped.
// Output, one line per program: name OK launches c0..c7 seconds | name LOADFAIL reason | name HANG launch=i (exit 3)
// | name FAULT error launch=i (exit 4). After HANG or FAULT the context is unusable: restart with --start.
// Build: g++ -O2 -std=c++17 -I/usr/local/cuda-13.3/include blindrun.cpp -L/usr/local/cuda-13.3/lib64/stubs -lcuda
#include <cuda.h>
#include <unistd.h>

#include <algorithm>
#include <cctype>
#include <cerrno>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <sstream>
#include <string>
#include <thread>
#include <utility>
#include <vector>

using Clock = std::chrono::steady_clock;

struct Program {
    std::string name, cubin;
    unsigned grid{}, block{}, cluster{}, launches{}, timeoutMs{}, seed{};
};

constexpr unsigned kBatch = 32;                 // iterations enqueued between watchdog waits
constexpr unsigned kAuxGrid = 64, kAuxBlock = 256;  // launch shape of `zero` and `check`

static const char* errName(CUresult rc) {
    const char* name = nullptr;
    cuGetErrorName(rc, &name);
    return name ? name : "CUDA_ERROR_UNKNOWN";
}

static void setup(CUresult rc, const char* call) {
    if (rc == CUDA_SUCCESS) return;
    std::fprintf(stderr, "%s: %s\n", call, errName(rc));
    std::exit(2);
}

// A CUDA error once launches began: the context may be unusable, so leave at once.
static void fault(const Program& p, CUresult rc, unsigned launch) {
    std::printf("%s\tFAULT\t%s launch=%u\n", p.name.c_str(), errName(rc), launch);
    std::fflush(stdout);
    _exit(4);
}

static bool parseUnsigned(const std::string& s, unsigned& out) {
    if (s.empty() || !std::isdigit(static_cast<unsigned char>(s[0]))) return false;
    char* end = nullptr;
    errno = 0;
    const unsigned long v = std::strtoul(s.c_str(), &end, 10);
    if (*end != '\0' || errno != 0 || v > 0xffffffffUL) return false;
    out = static_cast<unsigned>(v);
    return true;
}

// The whole manifest is read and checked before any CUDA call: a malformed line is the generator's bug.
static std::vector<Program> readManifest(const char* path) {
    std::ifstream in(path);
    if (!in) {
        std::fprintf(stderr, "cannot read %s\n", path);
        std::exit(2);
    }
    std::vector<Program> programs;
    std::string line;
    for (int number = 1; std::getline(in, line); ++number) {
        if (!line.empty() && line.back() == '\r') line.pop_back();
        if (line.empty() || line[0] == '#') continue;
        std::vector<std::string> f;
        std::stringstream fields(line);
        for (std::string field; std::getline(fields, field, '\t');) f.push_back(field);
        Program p;
        bool ok = f.size() == 8 && !f[0].empty() && !f[1].empty();
        if (ok) {
            p.name = f[0];
            p.cubin = f[1];
            ok = parseUnsigned(f[2], p.grid) && parseUnsigned(f[3], p.block) && parseUnsigned(f[4], p.cluster) &&
                 parseUnsigned(f[5], p.launches) && parseUnsigned(f[6], p.timeoutMs) && parseUnsigned(f[7], p.seed) &&
                 p.grid > 0 && p.block > 0 && p.cluster > 0 && p.timeoutMs > 0 && p.grid % p.cluster == 0;
        }
        if (!ok) {
            std::fprintf(stderr, "%s:%d: malformed line (8 tab-separated fields; grid a multiple of cluster)\n", path,
                         number);
            std::exit(2);
        }
        programs.push_back(p);
    }
    return programs;
}

static void run(const Program& p, CUstream stream) {
    CUmodule module{};
    CUresult rc = cuModuleLoad(&module, p.cubin.c_str());
    if (rc != CUDA_SUCCESS) {
        std::printf("%s\tLOADFAIL\tcuModuleLoad:%s\n", p.name.c_str(), errName(rc));
        return;
    }
    std::string reason;  // the first failure; later lookups still run but are not reported
    auto need = [&](CUresult r, const char* what) {
        if (r != CUDA_SUCCESS && reason.empty()) reason = std::string(what) + ":" + errName(r);
    };
    CUfunction zero{}, test{}, check{};
    CUdeviceptr cnt{};
    size_t bytes = 0;
    need(cuModuleGetFunction(&zero, module, "zero"), "zero");
    need(cuModuleGetFunction(&test, module, "test"), "test");
    need(cuModuleGetFunction(&check, module, "check"), "check");
    need(cuModuleGetGlobal(&cnt, &bytes, module, "cnt"), "cnt");
    unsigned long long c[8]{};
    if (reason.empty() && bytes != sizeof c) reason = "cnt size";
    if (reason.empty()) {
        const std::pair<CUfunction, unsigned> shapes[] = {{zero, kAuxBlock}, {check, kAuxBlock}, {test, p.block}};
        for (const auto& [function, block] : shapes) {
            int most = 0;
            need(cuFuncGetAttribute(&most, CU_FUNC_ATTRIBUTE_MAX_THREADS_PER_BLOCK, function), "attribute");
            if (reason.empty() && static_cast<unsigned>(most) < block) reason = "block";
        }
    }
    if (!reason.empty()) {
        std::printf("%s\tLOADFAIL\t%s\n", p.name.c_str(), reason.c_str());
        cuModuleUnload(module);
        return;
    }

    CUlaunchAttribute cluster{};
    cluster.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    cluster.value.clusterDim.x = p.cluster;
    cluster.value.clusterDim.y = 1;
    cluster.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = p.grid;
    config.gridDimY = config.gridDimZ = 1;
    config.blockDimX = p.block;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = 0;
    config.hStream = stream;
    config.attrs = &cluster;
    config.numAttrs = 1;

    const auto begin = Clock::now();
    if ((rc = cuMemsetD8Async(cnt, 0, bytes, stream)) != CUDA_SUCCESS) fault(p, rc, 0);
    for (unsigned first = 0; first < p.launches; first += kBatch) {
        const unsigned last = std::min(p.launches, first + kBatch);
        for (unsigned i = first; i < last; ++i) {
            unsigned launch = i, seed = p.seed;  // parameters are copied at each launch call
            void* one[] = {&launch};
            void* two[] = {&launch, &seed};
            rc = cuLaunchKernel(zero, kAuxGrid, 1, 1, kAuxBlock, 1, 1, 0, stream, one, nullptr);
            if (rc != CUDA_SUCCESS) fault(p, rc, i);
            rc = p.cluster > 1 ? cuLaunchKernelEx(&config, test, two, nullptr)
                               : cuLaunchKernel(test, p.grid, 1, 1, p.block, 1, 1, 0, stream, two, nullptr);
            if (rc != CUDA_SUCCESS) fault(p, rc, i);
            rc = cuLaunchKernel(check, kAuxGrid, 1, 1, kAuxBlock, 1, 1, 0, stream, one, nullptr);
            if (rc != CUDA_SUCCESS) fault(p, rc, i);
        }
        const auto enqueued = Clock::now();
        while ((rc = cuStreamQuery(stream)) == CUDA_ERROR_NOT_READY) {
            if (Clock::now() - enqueued >= std::chrono::milliseconds(p.timeoutMs)) {
                std::printf("%s\tHANG\tlaunch=%u\n", p.name.c_str(), first);
                std::fflush(stdout);
                _exit(3);
            }
            std::this_thread::sleep_for(std::chrono::microseconds(100));
        }
        if (rc != CUDA_SUCCESS) fault(p, rc, first);  // an asynchronous error from somewhere in this batch
    }
    const double seconds = std::chrono::duration<double>(Clock::now() - begin).count();

    if ((rc = cuMemcpyDtoH(c, cnt, sizeof c)) != CUDA_SUCCESS) fault(p, rc, p.launches);
    std::printf("%s\tOK\t%u", p.name.c_str(), p.launches);
    for (unsigned long long v : c) std::printf("\t%llu", v);
    std::printf("\t%.3f\n", seconds);
    if ((rc = cuModuleUnload(module)) != CUDA_SUCCESS) fault(p, rc, p.launches);
}

int main(int argc, char** argv) {
    std::setvbuf(stdout, nullptr, _IOLBF, 0);
    const char* manifest = nullptr;
    const char* only = nullptr;
    unsigned start = 0;
    for (int a = 1; a < argc; ++a) {
        if (!std::strcmp(argv[a], "--start") && a + 1 < argc && parseUnsigned(argv[a + 1], start)) {
            ++a;
        } else if (!std::strcmp(argv[a], "--only") && a + 1 < argc) {
            only = argv[++a];
        } else if (!manifest && argv[a][0] != '-') {
            manifest = argv[a];
        } else {
            manifest = nullptr;
            break;
        }
    }
    if (!manifest) {
        std::fprintf(stderr, "usage: %s MANIFEST [--start K] [--only NAME]\n", argv[0]);
        return 2;
    }
    const std::vector<Program> programs = readManifest(manifest);
    if (only && std::none_of(programs.begin(), programs.end(), [&](const Program& p) { return p.name == only; })) {
        std::fprintf(stderr, "no program named %s in %s\n", only, manifest);
        return 2;
    }

    setenv("CUDA_MODULE_LOADING", "EAGER", 1);
    setup(cuInit(0), "cuInit");
    CUdevice dev{};
    CUcontext context{};
    CUstream stream{};
    setup(cuDeviceGet(&dev, 0), "cuDeviceGet");
    setup(cuDevicePrimaryCtxRetain(&context, dev), "cuDevicePrimaryCtxRetain");
    setup(cuCtxSetCurrent(context), "cuCtxSetCurrent");
    setup(cuStreamCreate(&stream, CU_STREAM_NON_BLOCKING), "cuStreamCreate");
    char name[256]{};
    int major = 0, minor = 0, version = 0;
    setup(cuDeviceGetName(name, sizeof name, dev), "cuDeviceGetName");
    setup(cuDeviceGetAttribute(&major, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MAJOR, dev), "cuDeviceGetAttribute");
    setup(cuDeviceGetAttribute(&minor, CU_DEVICE_ATTRIBUTE_COMPUTE_CAPABILITY_MINOR, dev), "cuDeviceGetAttribute");
    setup(cuDriverGetVersion(&version), "cuDriverGetVersion");
    std::printf("#device\t%s\tsm_%d%d\tdriver %d\n", name, major, minor, version);

    for (size_t k = start; k < programs.size(); ++k)
        if (!only || programs[k].name == only) run(programs[k], stream);

    cuStreamDestroy(stream);
    cuDevicePrimaryCtxRelease(dev);
    return 0;
}
