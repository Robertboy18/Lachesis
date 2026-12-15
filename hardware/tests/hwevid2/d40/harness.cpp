#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>

struct Record {
    std::uint64_t raw, generic, back, extra;
    std::uint32_t typed, genericWord;
};

static_assert(sizeof(Record) == 40);

enum Site { SharedAlpha, SharedBeta, Tail, Peer, LocalAlpha, LocalBeta, ParamAlpha, ParamBeta,
            GlobalAlpha, GlobalBeta, Constant, Sites };

int main(int argc, char** argv) {
    if (argc != 5) {
        std::cerr << "usage: harness probe.cubin reverse extern tail_first (each 0|1)\n";
        return 2;
    }
    for (int arg = 2; arg < argc; ++arg) {
        if (std::string(argv[arg]) != "0" && std::string(argv[arg]) != "1") return 2;
    }
    const bool reverse = *argv[2] == '1', dynamic = *argv[3] == '1', tailFirst = *argv[4] == '1';
    const char* names[Sites]{"shared.alpha", "shared.beta", "shared.tail", "shared.peer",
                             "local.alpha", "local.beta", "param.alpha", "param.beta",
                             "global.alpha", "global.beta", "const"};
    const Device gpu;
    const CUmodule module = loadProbe(argv[1], "");
    CUfunction first{}, second{};
    CUDA(cuModuleGetFunction(&first, module, "layout_first"));
    CUDA(cuModuleGetFunction(&second, module, "layout_second"));
    CUdeviceptr out{}, globalAlpha{}, globalBeta{};
    std::size_t alphaBytes{}, betaBytes{};
    CUDA(cuModuleGetGlobal(&globalAlpha, &alphaBytes, module, "global_alpha"));
    CUDA(cuModuleGetGlobal(&globalBeta, &betaBytes, module, "global_beta"));
    if (alphaBytes != 16 || betaBytes != 16) {
        std::cerr << "Unexpected global symbol sizes: " << alphaBytes << ' ' << betaBytes << '\n';
        return 2;
    }
    std::array<std::array<Record, Sites>, 2> rows{};
    static_assert(sizeof(rows) == 880);
    CUDA(cuMemAlloc(&out, sizeof(rows)));

    CUlaunchAttribute cluster{};
    cluster.id = CU_LAUNCH_ATTRIBUTE_CLUSTER_DIMENSION;
    cluster.value.clusterDim.x = 2;
    cluster.value.clusterDim.y = cluster.value.clusterDim.z = 1;
    CUlaunchConfig config{};
    config.gridDimX = 2;
    config.gridDimY = config.gridDimZ = 1;
    config.blockDimX = 32;
    config.blockDimY = config.blockDimZ = 1;
    config.sharedMemBytes = dynamic ? 16 : 0;
    config.hStream = gpu.stream;
    config.attrs = &cluster;
    config.numAttrs = 1;

    std::cout << "reverse=" << reverse << " extern=" << dynamic << " tail_first=" << tailFirst
              << std::hex << " host_alpha=0x" << globalAlpha << " host_beta=0x" << globalBeta
              << std::dec << std::endl;
    unsigned executionErrors = 0, layoutMismatches = 0;
    const std::uint64_t pairStart = !dynamic && tailFirst ? 1040 : 1024;
    const std::uint64_t tailOffset = !dynamic && tailFirst ? 1024 : 1088;
    for (unsigned launch = 0; launch < 3; ++launch) {
        const bool alternate = launch == 1;
        std::uint32_t alpha = 0x3101 + launch * 16, beta = 0x3102 + launch * 16;
        void* args[]{reverse ? &beta : &alpha, reverse ? &alpha : &beta, &out};
        CUDA(cuMemsetD32Async(out, UINT32_MAX, sizeof(rows) / 4, gpu.stream));
        CUDA(cuLaunchKernelEx(&config, alternate ? second : first, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, sizeof(rows)));

        for (unsigned rank = 0; rank < rows.size(); ++rank) {
            const unsigned peer = rank ^ 1;
            const auto& row = rows[rank];
            const std::uint32_t values[Sites]{0x1101 + rank * 256, 0x1102 + rank * 256,
                0x1103 + rank * 256, 0x1101 + peer * 256, 0x2101, 0x2102,
                alpha, beta, 0x4101, 0x4102, 0x5101};
            const auto base = [&row](Site site) { return row[site].generic - row[site].raw; };
            for (unsigned site = 0; site < Sites; ++site) {
                const auto& record = row[site];
                const bool valid = record.raw != UINT64_MAX && record.generic >= record.raw &&
                    record.back == record.raw && record.typed == values[site] && record.genericWord == values[site];
                executionErrors += !valid;
                std::cout << "launch=" << launch << " entry=" << (alternate ? "second" : "first")
                          << " rank=" << rank << " site=" << names[site] << std::hex
                          << " raw=0x" << record.raw << " generic=0x" << record.generic
                          << " back=0x" << record.back << " base=0x" << record.generic - record.raw
                          << " extra=0x" << record.extra << " typed=0x" << record.typed
                          << " load=0x" << record.genericWord << std::dec << " valid=" << valid << '\n';
            }
            const auto rankBits = std::uint64_t(rank) << 24;
            const bool sharedLayout = row[SharedAlpha].raw == rankBits + pairStart + (reverse ? 16 : 0) &&
                row[SharedBeta].raw == rankBits + pairStart + (reverse ? 0 : 16) && row[Tail].raw == rankBits + tailOffset;
            const bool peerEncoding = row[Peer].raw == rows[peer][SharedAlpha].raw && row[Peer].generic == row[Peer].extra;
            const auto localStart = row[reverse ? LocalBeta : LocalAlpha].raw;
            const auto globalStart = std::min(row[GlobalAlpha].raw, row[GlobalBeta].raw);
            const bool localOrder = row[reverse ? LocalAlpha : LocalBeta].raw == localStart + 16;
            const bool paramOrder = row[ParamAlpha].raw == (reverse ? 4 : 0) && row[ParamBeta].raw == (reverse ? 0 : 4);
            const bool globalOrder = row[reverse ? GlobalBeta : GlobalAlpha].raw == globalStart &&
                row[reverse ? GlobalAlpha : GlobalBeta].raw == globalStart + 16;
            const bool globalSymbols = row[GlobalAlpha].raw == globalAlpha && row[GlobalBeta].raw == globalBeta &&
                base(GlobalAlpha) == 0 && base(GlobalBeta) == 0;
            const bool paramInGlobal = row[ParamAlpha].extra == row[ParamAlpha].generic &&
                row[ParamBeta].extra == row[ParamBeta].generic;
            const bool windowAgreement = base(SharedAlpha) == base(SharedBeta) && base(SharedAlpha) == base(Tail) &&
                base(SharedAlpha) == base(Peer) && base(LocalAlpha) == base(LocalBeta) && base(ParamAlpha) == base(ParamBeta);
            const bool granules = base(SharedAlpha) % (1ULL << 32) == 0 && base(LocalAlpha) % (1ULL << 24) == 0 &&
                base(ParamAlpha) % (1ULL << 7) == 0;
            const bool literalBases = base(SharedAlpha) == (1ULL << 40) && base(LocalAlpha) == (1ULL << 41) &&
                base(ParamAlpha) == (1ULL << 42);
            const bool matches = sharedLayout && peerEncoding && localOrder && paramOrder && globalOrder &&
                globalSymbols && paramInGlobal && windowAgreement && granules;
            layoutMismatches += !matches;
            std::cout << "launch=" << launch << " rank=" << rank << " shared_layout=" << sharedLayout
                      << " peer_encoding=" << peerEncoding << " local_order=" << localOrder
                      << " param_order=" << paramOrder << " global_order=" << globalOrder
                      << " global_symbols=" << globalSymbols << " param_in_global=" << paramInGlobal
                      << " window_agreement=" << windowAgreement << " d68_granules=" << granules
                      << " old_d40_literal_bases=" << literalBases << std::hex
                      << " local_start=0x" << localStart << " global_start=0x" << globalStart << std::dec << '\n';
        }
    }
    std::cout << "cta_trials=6 execution_errors=" << executionErrors << " layout_mismatches=" << layoutMismatches << std::endl;
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return executionErrors ? 2 : layoutMismatches ? 1 : 0;
}
