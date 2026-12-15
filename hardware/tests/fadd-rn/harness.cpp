// HWADD1's host side (README.md). Two modes, each one module (PTX through the driver's JIT, or a cubin):
//   harness probe.ptx|cubin jit.cubin pairs IN OUT
//     IN is gen.py's pairs.bin (two u32 per pair); OUT gets the probe's result word for each pair, u32 little-endian.
//     The output is prefilled with 0xffffffff, which no probe result for a non-NaN sum can be.
//   harness c111.ptx|cubin jit.cubin cumsum ENTRY IN OUT FILL stream|legacy
//     IN is gen.py's cumsum.bin; for each record (u32 L, u32 R, u16 G, u16 T, then R rows of L bf16) one launch of
//     ENTRY, c111-cumsum's kernel, on G CTAs of T threads, R / G rows each (thread t takes rows t, t + 128, ...,
//     K:c111-cumsum:64-66); OUT gets every record's R * L output words in order, prefilled with the word FILL.
//     `stream` copies, prefills and reads back on the kernel's stream. `legacy` makes HWADD1's calls, the copy, the
//     prefill and the readback on the legacy default stream, as the other harnesses make theirs: a control of
//     driver.hpp's blocking stream, which orders them with the launch (HWADD2; on HWADD1's non-blocking stream the
//     prefill landed after c111's first stores), a FILL word left in OUT showing a prefill that landed late.
#include "driver.hpp"

#include <cstdint>
#include <cstring>

namespace {

std::vector<std::uint8_t> readAll(const char* path) {
    std::ifstream in(path, std::ios::binary);
    if (!in) {
        std::cerr << "cannot read " << path << '\n';
        std::exit(2);
    }
    return {std::istreambuf_iterator<char>(in), {}};
}

void writeAll(const char* path, const std::vector<std::uint32_t>& words) {
    std::ofstream out(path, std::ios::binary);
    if (!out.write(reinterpret_cast<const char*>(words.data()), words.size() * 4)) {
        std::cerr << "cannot write " << path << '\n';
        std::exit(2);
    }
}

std::uint32_t u32At(const std::vector<std::uint8_t>& b, std::size_t i) {
    std::uint32_t w;
    std::memcpy(&w, b.data() + i, 4);
    return w;
}

std::uint16_t u16At(const std::vector<std::uint8_t>& b, std::size_t i) {
    std::uint16_t w;
    std::memcpy(&w, b.data() + i, 2);
    return w;
}

int pairs(const Device& gpu, CUmodule module, const char* inPath, const char* outPath) {
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));
    const auto input = readAll(inPath);
    if (input.size() % 8 || input.empty() || input.size() / 8 > 0xffffffffu) return 2;
    std::uint32_t n = input.size() / 8;
    CUdeviceptr in{}, out{};
    CUDA(cuMemAlloc(&in, input.size()));
    CUDA(cuMemAlloc(&out, 4ull * n));
    CUDA(cuMemcpyHtoDAsync(in, input.data(), input.size(), gpu.stream));
    CUDA(cuMemsetD32Async(out, 0xffffffffu, n, gpu.stream));
    void* args[]{&in, &out, &n};
    CUDA(cuLaunchKernel(probe, 4 * gpu.sms, 1, 1, 256, 1, 1, 0, gpu.stream, args, nullptr));
    gpu.wait();
    std::vector<std::uint32_t> words(n);
    CUDA(cuMemcpyDtoHAsync(words.data(), out, 4ull * n, gpu.stream));
    gpu.wait();
    writeAll(outPath, words);
    std::cout << "pairs=" << n << " blocks=" << 4 * gpu.sms << " threads=256\n";
    CUDA(cuMemFree(in));
    CUDA(cuMemFree(out));
    return 0;
}

int cumsum(const Device& gpu, CUmodule module, const char* entry, const char* inPath, const char* outPath,
           std::uint32_t fill, bool legacy) {
    CUfunction kernel{};
    CUDA(cuModuleGetFunction(&kernel, module, entry));
    const auto input = readAll(inPath);
    std::vector<std::uint32_t> all;
    std::size_t at = 0;
    while (at + 12 <= input.size()) {
        const std::uint32_t len = u32At(input, at), rows = u32At(input, at + 4);
        const std::uint32_t ctas = u16At(input, at + 8), threads = u16At(input, at + 10);
        at += 12;
        const std::size_t elems = std::size_t(len) * rows;
        // Rows no thread takes would go unwritten by design: with fewer than 128 threads (`.maxntid`), a CTA's rows
        // must not outnumber them.
        if (!len || len % 4 || !ctas || rows % ctas || !threads || threads > 128 ||
            (threads < 128 && rows / ctas > threads) || at + 2 * elems > input.size()) {
            std::cerr << "bad cumsum record at byte " << at - 12 << '\n';
            return 2;
        }
        CUdeviceptr in{}, out{};
        CUDA(cuMemAlloc(&in, 2 * elems));
        CUDA(cuMemAlloc(&out, 4 * elems));
        if (legacy) {
            CUDA(cuMemcpyHtoD(in, input.data() + at, 2 * elems));
            CUDA(cuMemsetD32(out, fill, elems));
        } else {
            CUDA(cuMemcpyHtoDAsync(in, input.data() + at, 2 * elems, gpu.stream));
            CUDA(cuMemsetD32Async(out, fill, elems, gpu.stream));
        }
        // The kernel's Params (K:c111-cumsum:18-25): two u32 at 0 whose product bounds the CTA index, the rows per CTA
        // at 8, the row length at 12, the bf16 input at 16 and the f32 output at 24; the rest of its 72 bytes unread.
        alignas(8) std::uint8_t params[72]{};
        const std::uint32_t head[4]{ctas, 1, rows / ctas, len};
        std::memcpy(params, head, sizeof head);
        std::memcpy(params + 16, &in, 8);
        std::memcpy(params + 24, &out, 8);
        void* args[]{params};
        CUDA(cuLaunchKernel(kernel, ctas, 1, 1, threads, 1, 1, 0, gpu.stream, args, nullptr));
        gpu.wait();
        std::vector<std::uint32_t> words(elems);
        if (legacy) {
            CUDA(cuMemcpyDtoH(words.data(), out, 4 * elems));
        } else {
            CUDA(cuMemcpyDtoHAsync(words.data(), out, 4 * elems, gpu.stream));
            gpu.wait();
        }
        all.insert(all.end(), words.begin(), words.end());
        std::cout << "cumsum L=" << len << " rows=" << rows << " ctas=" << ctas << " threads=" << threads << '\n';
        CUDA(cuMemFree(in));
        CUDA(cuMemFree(out));
        at += 2 * elems;
    }
    if (at != input.size()) {
        std::cerr << "trailing bytes in " << inPath << '\n';
        return 2;
    }
    writeAll(outPath, all);
    return 0;
}

}  // namespace

int main(int argc, char** argv) {
    const std::string mode = argc > 3 ? argv[3] : "";
    const std::string order = argc == 9 ? argv[8] : "";
    if (!((mode == "pairs" && argc == 6) || (mode == "cumsum" && argc == 9 && (order == "stream" || order == "legacy")))) {
        std::cerr << "usage: harness module jit.cubin pairs IN OUT | harness module jit.cubin cumsum ENTRY IN OUT FILL "
                     "stream|legacy\n";
        return 2;
    }
    const Device gpu;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    const int rc = mode == "pairs" ? pairs(gpu, module, argv[4], argv[5])
                                   : cumsum(gpu, module, argv[4], argv[5], argv[6],
                                            std::uint32_t(std::stoul(argv[7], nullptr, 0)), order == "legacy");
    CUDA(cuModuleUnload(module));
    return rc;
}
