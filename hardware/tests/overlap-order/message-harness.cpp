// Runs message-probes.py's rows. Each plan line is PLACE PAIR LEVER MULT EPOCHS LAUNCHES FLAGS[,FLAGS...];
// the flag rows alternate launch by launch. Stops with status 10 at a stale or odd value in a question row (rows.txt's
// last field: both halves order).
#include "driver.hpp"

#include <algorithm>
#include <cstdint>
#include <cstring>
#include <map>
#include <sstream>

constexpr unsigned lanes = 32, warps = 8, payloadLines = 1u << 22;
constexpr std::size_t payloadBytes = std::size_t(payloadLines) * 128, noiseBytes = std::size_t(1) << 28;

struct Out {
    std::uint32_t checked, stale, odd, late, timeouts, primebad, firstBad, readerSm, writerSm;
    std::uint32_t maxCycles; // the timed build's: the most cycles of the row's timed step (message-probes.py)
    std::uint64_t observed;
    std::uint32_t slow[4]; // and how often they passed 1,500, 3,000 and 6,000
};
static_assert(sizeof(Out) == 64);

struct Sum {
    std::uint64_t checked{}, stale{}, odd{}, late{}, timeouts{}, primebad{}, sameSm{}, slow[3]{}, maxCycles{};
    std::string first;
};

static std::vector<std::string> split(const std::string& s, char c) {
    std::vector<std::string> v; std::stringstream in(s); std::string t;
    while (std::getline(in, t, c)) v.push_back(t);
    return v;
}

int main(int argc, char** argv) {
    if (argc == 4 && !std::strcmp(argv[1], "jit")) {
        Device gpu;
        std::ifstream input(argv[2], std::ios::binary);
        std::string ptx{std::istreambuf_iterator<char>(input), {}};
        ptx.push_back('\0');
        char errors[8192]{};
        CUjit_option opts[]{CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES, CU_JIT_GENERATE_LINE_INFO};
        void* values[]{errors, reinterpret_cast<void*>(sizeof errors), reinterpret_cast<void*>(1)};
        CUlinkState link{};
        CUDA(cuLinkCreate(3, opts, values, &link));
        CUresult rc = cuLinkAddData(link, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(), argv[2], 0, nullptr, nullptr);
        if (rc != CUDA_SUCCESS) std::cerr << errors << '\n';
        CUDA(rc);
        void* image{}; std::size_t size{};
        CUDA(cuLinkComplete(link, &image, &size));
        std::ofstream(argv[3], std::ios::binary).write(static_cast<const char*>(image), size);
        CUDA(cuLinkDestroy(link));
        return 0;
    }
    if (argc != 5) { std::cerr << "usage: message-harness jit PTX CUBIN | message-harness CUBIN ROWS PLAN SEED\n"; return 2; }
    std::map<std::string, std::uint64_t> expected;
    std::map<std::string, bool> ordered;
    {
        std::ifstream in(argv[2]); std::string a, b, c; std::uint64_t e; int q;
        while (in >> a >> b >> c >> e >> q) { expected[a + "_" + b] = e; ordered[a + "_" + b + "_" + c] = q; }
    }
    Device gpu;
    CUmodule module{};
    CUDA(cuModuleLoad(&module, argv[1]));
    const unsigned maxEpochs = 256;
    const std::size_t flagBytes = std::size_t(1u << 21) * 128, gateBytes = std::size_t(gpu.sms) * maxEpochs * 128;
    const std::size_t outBytes = (1u << 20) + std::size_t(gpu.sms) * lanes * warps * 8;
    CUdeviceptr arena, flags, gates, out, noise;
    CUDA(cuMemAlloc(&arena, payloadBytes)); CUDA(cuMemAlloc(&flags, flagBytes)); CUDA(cuMemAlloc(&gates, gateBytes));
    CUDA(cuMemAlloc(&out, outBytes)); CUDA(cuMemAlloc(&noise, noiseBytes));
    CUDA(cuMemsetD8(noise, 0, noiseBytes));
    unsigned nonce = std::stoul(argv[4]);
    std::ifstream plan(argv[3]);
    std::string text;
    int status = 0;
    while (std::getline(plan, text)) {
        if (text.empty() || text[0] == '#') continue;
        std::stringstream in(text);
        std::string place, pair, flagset; unsigned lever, mult, epochs, launches;
        if (!(in >> place >> pair >> lever >> mult >> epochs >> launches >> flagset) || epochs > maxEpochs) { std::cerr << "bad plan: " << text << '\n'; return 2; }
        const bool cross = place.rfind("global_xcta", 0) == 0;
        unsigned groups = cross ? gpu.sms / 2 : gpu.sms;
        const unsigned grid = cross ? 2 * groups : groups;
        const auto sets = split(flagset, ',');
        std::vector<CUfunction> kernels; std::vector<unsigned> shared; std::vector<Sum> sums(sets.size());
        for (const auto& f : sets) {
            CUfunction k; const std::string name = "mp_" + place + "_" + pair + "_" + f;
            CUDA(cuModuleGetFunction(&k, module, name.c_str()));
            int optIn{}, fixed{}, occupancy{};
            CUDA(cuDeviceGetAttribute(&optIn, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, gpu.dev));
            CUDA(cuFuncGetAttribute(&fixed, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, k));
            CUDA(cuFuncSetAttribute(k, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, optIn - fixed));
            CUDA(cuOccupancyMaxActiveBlocksPerMultiprocessor(&occupancy, k, lanes * warps, optIn - fixed));
            if (occupancy != 1) { std::cerr << "occupancy " << occupancy << '\n'; return 2; }
            kernels.push_back(k); shared.push_back(optIn - fixed);
        }
        const auto begin = std::chrono::steady_clock::now();
        std::vector<Out> host(groups * lanes);
        for (unsigned l = 0; l < launches; ++l) {
            ++nonce;
            for (std::size_t f = 0; f < sets.size(); ++f) {
                CUDA(cuMemsetD8(arena, 0, payloadBytes)); CUDA(cuMemsetD8(flags, 0, flagBytes));
                CUDA(cuMemsetD8(gates, 0, gateBytes)); CUDA(cuMemsetD8(out, 0, 1u << 20));
                unsigned seed = nonce * 977;
                void* args[]{&arena, &flags, &gates, &out, &noise, &epochs, &seed, &lever, &mult, &groups};
                CUDA(cuLaunchCooperativeKernel(kernels[f], grid, 1, 1, lanes * warps, 1, 1, shared[f], gpu.stream, args));
                gpu.wait();
                CUDA(cuMemcpyDtoH(host.data(), out, host.size() * sizeof(Out)));
                Sum& s = sums[f];
                for (std::size_t i = 0; i < host.size(); ++i) {
                    const Out& o = host[i];
                    if (cross && o.readerSm == o.writerSm) { ++s.sameSm; continue; }
                    for (int j = 0; j < 3; ++j) s.slow[j] += o.slow[j];
                    s.maxCycles = std::max<std::uint64_t>(s.maxCycles, o.maxCycles);
                    s.checked += o.checked; s.stale += o.stale; s.odd += o.odd; s.late += o.late;
                    s.timeouts += o.timeouts; s.primebad += o.primebad;
                    if (o.firstBad && s.first.empty()) {
                        std::ostringstream first;
                        first << " first_bad[launch=" << l << " seed=" << seed << " group=" << i / lanes << " lane=" << i % lanes
                              << " epoch=" << o.firstBad - 1 << " observed=0x" << std::hex << o.observed << " expected=0x" << expected[place + "_" + pair]
                              << std::dec << " readerSm=" << o.readerSm << " writerSm=" << o.writerSm << "]";
                        s.first = first.str();
                    }
                }
            }
        }
        const double seconds = std::chrono::duration<double>(std::chrono::steady_clock::now() - begin).count();
        for (std::size_t f = 0; f < sets.size(); ++f) {
            const Sum& s = sums[f];
            const bool question = ordered.at(place + "_" + pair + "_" + sets[f]) && (s.stale || s.odd);
            std::cout << (question ? "STOP " : "") << place << ' ' << pair << ' ' << sets[f] << " lever=" << lever << " mult=" << mult
                      << " launches=" << launches << " checked=" << s.checked << " stale=" << s.stale << " odd=" << s.odd
                      << " flag_first_seen_unset=" << s.late << " timeouts=" << s.timeouts << " primebad=" << s.primebad << " same_sm=" << s.sameSm;
            if (s.maxCycles)
                std::cout << " timed_gt1500=" << s.slow[0] << " gt3000=" << s.slow[1] << " gt6000=" << s.slow[2] << " max_cycles=" << s.maxCycles;
            std::cout << " sec=" << seconds << s.first << std::endl;
            if (question) status = 10;
        }
        if (status) return status;
    }
    return status;
}
