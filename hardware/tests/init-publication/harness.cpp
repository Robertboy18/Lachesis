// HWTEST4 init-publication harness: loads probe.ptx (driver JIT, cubin saved) or a cubin, launches two-CTA
// clusters at one CTA per SM, and tallies each trial by its flags and the state its word held after inval.
#include <cuda.h>

#include <array>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <map>
#include <string>
#include <thread>
#include <vector>

static void check(CUresult rc, const char* call) {
    if (rc == CUDA_SUCCESS) return;
    const char* name = nullptr;
    const char* text = nullptr;
    cuGetErrorName(rc, &name);
    cuGetErrorString(rc, &text);
    std::cerr << call << ": " << (name ? name : "CUDA error") << " (" << rc << "): " << (text ? text : "") << '\n';
    std::exit(1);
}
#define CUDA(call) check((call), #call)

static CUmodule load(const std::string& file, const std::string& cubin) {
    CUmodule module{};
    if (file.size() >= 6 && file.substr(file.size() - 6) == ".cubin") {
        CUDA(cuModuleLoad(&module, file.c_str()));
        return module;
    }
    std::ifstream input(file, std::ios::binary);
    std::string ptx{std::istreambuf_iterator<char>(input), {}};
    if (ptx.empty()) {
        std::cerr << "No PTX read from " << file << '\n';
        std::exit(2);
    }
    ptx.push_back('\0');
    char errors[8192]{};
    CUjit_option opts[]{CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES};
    void* values[]{errors, reinterpret_cast<void*>(sizeof errors)};
    CUlinkState link{};
    CUDA(cuLinkCreate(2, opts, values, &link));
    const CUresult added = cuLinkAddData(link, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(), file.c_str(), 0, nullptr, nullptr);
    if (added != CUDA_SUCCESS) std::cerr << errors << '\n';
    CUDA(added);
    void* image{};
    std::size_t size{};
    const CUresult completed = cuLinkComplete(link, &image, &size);
    if (completed != CUDA_SUCCESS) std::cerr << errors << '\n';
    CUDA(completed);
    std::ofstream dump(cubin, std::ios::binary);
    if (!dump.write(static_cast<const char*>(image), size)) {
        std::cerr << "Cannot write JIT cubin to " << cubin << '\n';
        std::exit(2);
    }
    CUDA(cuModuleLoadData(&module, image));
    CUDA(cuLinkDestroy(link));
    return module;
}

// The word's bytes after inval encode the barrier's last state (T833): bit 63 the phase, bits 62-43 2^20 minus
// the pending count, bits 20-1 2^20 minus the expected count; ONE is count 1 after exactly one completed phase.
constexpr std::uint64_t ONE = 0xfffff800001ffffeull;
static int classOf(std::uint64_t w) {
    const unsigned count = (1u << 20) - ((w >> 1) & 0xfffff), phase = w >> 63;
    if (w == ONE) return 0;          // one: phase 0 completed, nothing more
    if (count == 1 && !phase) return 1;  // open: initialized, phase 0 never completed
    if (count == 3) return 2;        // old: the sentinel's count (0xffffe800001ffffa), so an operation used the old bytes
    return 3;                        // other
}

int main(int argc, char** argv) {
    const bool jitOnly = argc == 4 && std::string(argv[3]) == "jit";  // compile with the driver's JIT, save the cubin, launch nothing
    if (argc != 6 && !jitOnly) {
        std::cerr << "usage: harness probe.ptx|probe.cubin jit.cubin launches trials site | harness kernel.ptx jit.cubin jit\n";
        return 2;
    }
    const unsigned launches = jitOnly ? 1 : std::stoul(argv[3]), trials = jitOnly ? 1 : std::stoul(argv[4]);
    const bool cluster = !jitOnly && std::string(argv[5]) == "1";
    if (launches < 1 || launches > 65536 || trials < 1 || trials > 256) return 2;

    CUdevice dev{};
    CUcontext context{};
    CUstream stream{};
    CUevent done{};
    int sms{}, version{};
    char name[128]{};
    CUDA(cuInit(0));
    CUDA(cuDeviceGet(&dev, 0));
    CUDA(cuDevicePrimaryCtxRetain(&context, dev));
    CUDA(cuCtxSetCurrent(context));
    CUDA(cuStreamCreate(&stream, CU_STREAM_NON_BLOCKING));
    CUDA(cuEventCreate(&done, CU_EVENT_DISABLE_TIMING));
    CUDA(cuDeviceGetAttribute(&sms, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, dev));
    CUDA(cuDriverGetVersion(&version));
    CUDA(cuDeviceGetName(name, sizeof name, dev));
    std::cout << "device=" << name << " sm_count=" << sms << " driver=" << version << std::endl;

    const CUmodule module = load(argv[1], argv[2]);
    if (jitOnly) {
        CUDA(cuModuleUnload(module));
        return 0;
    }
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    int optIn{}, perSm{}, staticBytes{}, reserved{};
    CUDA(cuDeviceGetAttribute(&optIn, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, dev));
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, dev));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, dev));
    CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
    const int dynamicBytes = optIn - staticBytes;
    if (dynamicBytes < 0 || 2 * (staticBytes + dynamicBytes + reserved) <= perSm) {
        std::cerr << "Setup cannot enforce one CTA per SM: static=" << staticBytes << " opt_in=" << optIn << " per_sm=" << perSm << '\n';
        return 2;
    }
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamicBytes));
    CUlaunchAttribute attr{};
    attr.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    attr.value.clusterDim.x = 2;
    attr.value.clusterDim.y = attr.value.clusterDim.z = 1;
    CUlaunchConfig cfg{};
    cfg.gridDimX = 2 * (sms / 2);
    cfg.gridDimY = cfg.gridDimZ = 1;
    cfg.blockDimX = 256;
    cfg.blockDimY = cfg.blockDimZ = 1;
    cfg.sharedMemBytes = dynamicBytes;
    cfg.hStream = stream;
    cfg.attrs = &attr;
    cfg.numAttrs = 1;
    std::cout << "grid=" << cfg.gridDimX << " cluster=2 trials_per_cta=" << trials << " static_shared=" << staticBytes
              << " dynamic_shared=" << dynamicBytes << std::endl;

    // flags: bit 0 first query true, 1 phase 0 seen, 2 ran, 3 flag never seen, 4 seen at the first poll, 8-13 the race's
    // delay index (16 cycles each), SM << 16; then cycles from the op's issue (indicative: read after a barrier), word lo, hi
    using Record = std::array<std::uint32_t, 4>;
    const std::size_t records = std::size_t(cfg.gridDimX) * trials;
    std::vector<Record> rows(records);
    CUdeviceptr out{}, in{};
    CUDA(cuMemAlloc(&out, records * sizeof(Record)));
    CUDA(cuMemAlloc(&in, std::size_t(trials) * 16));
    CUDA(cuMemsetD8Async(in, 0x11, std::size_t(trials) * 16, stream));
    void* args[]{&out, &in};

    const char* classes[]{"one", "open", "old", "other"};
    std::uint64_t expected = 0, ran = 0, flagTimeout = 0, firstPoll = 0, joint[2][2][4]{};
    std::map<unsigned, std::array<std::uint64_t, 2>> delays;  // race rows: trials and non-ONE words by delay index
    std::uint64_t waits[8]{};  // cycles from the op to phase 0 seen, completed trials: < 256 << k, last open
    std::map<std::uint64_t, std::uint64_t> others;
    int printed = 0;
    const auto begin = std::chrono::steady_clock::now();
    unsigned launched = 0;
    for (unsigned launch = 0; launch < launches; ++launch) {
        if (std::chrono::steady_clock::now() - begin > std::chrono::seconds(20)) break;
        ++launched;
        CUDA(cuMemsetD32Async(out, 0, records * sizeof(Record) / 4, stream));
        CUDA(cuLaunchKernelEx(&cfg, probe, args, nullptr));
        CUDA(cuEventRecord(done, stream));
        const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(4);
        CUresult rc;
        while ((rc = cuEventQuery(done)) == CUDA_ERROR_NOT_READY) {
            if (std::chrono::steady_clock::now() >= deadline) {
                std::cerr << "HOST_WATCHDOG: launch did not finish in four seconds\n";
                std::_Exit(124);
            }
            std::this_thread::sleep_for(std::chrono::microseconds(100));
        }
        CUDA(rc);
        CUDA(cuMemcpyDtoH(rows.data(), out, records * sizeof(Record)));
        if (launch == 0 && std::getenv("RECORDS")) {  // the first launch's raw records, every trial
            std::ofstream raw(std::getenv("RECORDS"), std::ios::binary);
            raw.write(reinterpret_cast<const char*>(rows.data()), records * sizeof(Record));
        }
        for (std::size_t r = 0; r < records; ++r) {
            if (cluster && (r / trials) % 2) continue;  // rank 1 records nothing; its trials are rank 0's
            ++expected;
            const auto& row = rows[r];
            flagTimeout += (row[0] >> 3) & 1;
            if (!(row[0] & 4)) continue;
            ++ran;
            const std::uint64_t word = std::uint64_t(row[3]) << 32 | row[2];
            const int seen = (row[0] >> 1) & 1, first = row[0] & 1, kind = classOf(word);
            ++joint[seen][first][kind];
            firstPoll += (row[0] >> 4) & 1;
            auto& bin = delays[(row[0] >> 8) & 63];
            ++bin[0];
            bin[1] += kind != 0;
            if (kind == 3) ++others[word];
            if ((kind || !seen) && printed < 16) {  // each trial whose word is not ONE or whose phase 0 was never seen
                ++printed;
                std::cout << "trial launch=" << launch << " cta=" << r / trials << " t=" << r % trials << " sm=" << (row[0] >> 16)
                          << " flags=" << (row[0] & 15) << " cycles=" << row[1] << " word=0x" << std::hex << word << std::dec << '\n';
            }
            if (seen) {
                int k = 0;
                while (k < 7 && row[1] >= (256u << k)) ++k;
                ++waits[k];
            }
        }
    }
    std::cout << "launches=" << launched << " expected=" << expected << " ran=" << ran << " flag_timeout=" << flagTimeout
              << " first_poll=" << firstPoll << '\n';
    for (int seen = 1; seen >= 0; --seen)
        for (int first = 0; first < 2; ++first) {
            std::cout << (seen ? "seen" : "timeout") << " first_true=" << first;
            for (int kind = 0; kind < 4; ++kind) std::cout << ' ' << classes[kind] << '=' << joint[seen][first][kind];
            std::cout << '\n';
        }
    std::cout << "wait";
    for (int k = 0; k < 8; ++k) std::cout << (k < 7 ? " <" : " >=") << (256u << (k < 7 ? k : 6)) << '=' << waits[k];
    std::cout << '\n';
    if (delays.size() > 1)
        for (const auto& [d, bin] : delays) std::cout << "delay=" << d * 16 << " trials=" << bin[0] << " not_one=" << bin[1] << '\n';
    int shown = 0;
    for (const auto& [word, n] : others)
        if (shown++ < 8) std::cout << "other_word=0x" << std::hex << word << std::dec << " n=" << n << '\n';
    CUDA(cuMemFree(in));
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    CUDA(cuEventDestroy(done));
    CUDA(cuStreamDestroy(stream));
    CUDA(cuDevicePrimaryCtxRelease(dev));
    return 0;
}
