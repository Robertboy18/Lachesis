// HWALLOC1's host side (README.md). usage: harness probe.ptx|.cubin jit.cubin per_sm threads blocks launches trials hold_ns
// per_sm 1: a footprint c with per-SM shared < 2c (one CTA per SM); per_sm 2: 2c <= per-SM shared < 3c, and two CTAs'
// registers must fit (a successor can start on the SM once the holder relinquishes its permit). blocks 0 means one per SM.
#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>

namespace {
constexpr int kWords = 24;
using Row = std::array<std::uint32_t, kWords>;
const char* const kNames[kWords] = {
    "trials", "wrong", "sentinel", "xonly", "final_wrong", "final_sentinel", "final_xonly", "base_bad",
    "s_lane0", "s_lane5", "s_mask", "s_observer", "s_any", "s_other", "long_trials", "busy_iters",
    "ex_value", "ex_pos", "smid_warpids", "tag", "final_ex_value", "final_ex_pos", "longest_ns", "elected"};
bool summed(int w) { return w <= 15 && w != 10; }
}  // namespace

int main(int argc, char** argv) {
    if (argc != 9) {
        std::cerr << "usage: harness probe jit.cubin per_sm threads blocks launches trials hold_ns\n";
        return 2;
    }
    const int perSmCtas = std::stoi(argv[3]);
    const int threads = std::stoi(argv[4]);
    int blocks = std::stoi(argv[5]);
    const int launches = std::stoi(argv[6]);
    const unsigned trials = std::stoul(argv[7]);
    const unsigned hold = std::stoul(argv[8]);
    if ((perSmCtas != 1 && perSmCtas != 2) || threads != 256 || blocks < 0 || blocks > 8192 ||
        launches < 1 || launches > 100000) return 2;

    const Device gpu;
    if (!blocks) blocks = gpu.sms;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));

    int perSm{}, staticBytes{}, reserved{}, regs{}, regsPerSm{};
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
    CUDA(cuDeviceGetAttribute(&regsPerSm, CU_DEVICE_ATTRIBUTE_MAX_REGISTERS_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
    CUDA(cuFuncGetAttribute(&regs, CU_FUNC_ATTRIBUTE_NUM_REGS, probe));
    const unsigned dynamicBytes = perSm / (perSmCtas + 1) + 1024;
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamicBytes));
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100));
    const long footprint = (dynamicBytes + staticBytes + 127L) / 128 * 128 + reserved;
    const long ctaRegs = (threads / 32) * ((regs * 32L + 255) / 256 * 256);
    std::cout << "per_sm=" << perSmCtas << " blocks=" << blocks << " threads=" << threads << " launches=" << launches
              << " trials=" << trials << " hold_ns=" << hold << " dynamic_shared=" << dynamicBytes
              << " static_shared=" << staticBytes << " reserved_shared=" << reserved << " cta_footprint=" << footprint
              << " shared_per_sm=" << perSm << " regs=" << regs << " cta_regs=" << ctaRegs
              << " regs_per_sm=" << regsPerSm << " carveout=100" << std::endl;
    if (dynamicBytes < 36 * 1024) return 2;
    if (perSmCtas == 1 && 2 * footprint <= perSm) return 2;
    if (perSmCtas == 2 && (2 * footprint > perSm || 3 * footprint <= perSm || 2 * ctaRegs > regsPerSm)) return 2;

    std::vector<Row> rows(blocks);
    const auto bytes = rows.size() * sizeof(Row);
    CUdeviceptr out{}, arena{};
    CUDA(cuMemAlloc(&out, bytes));
    CUDA(cuMemAlloc(&arena, 4096 * 4));
    CUDA(cuMemsetD32(arena, 0, 4096));
    void* args[]{&out, &arena, const_cast<unsigned*>(&trials), const_cast<unsigned*>(&hold)};
    std::array<unsigned long long, kWords> total{};
    std::uint32_t mask = 0, longest = 0, elected = 0;
    unsigned long long ctas = 0, wrongCtas = 0, finalWrongCtas = 0, shown = 0, warp0Off = 0, warp4Off = 0;
    unsigned long long predecessors = 0;  // CTAs with a later CTA on their SM in the same launch: blocks less SMs used
    for (int launch = 0; launch < launches; ++launch) {
        CUDA(cuMemsetD32Async(out, 0, bytes / 4, gpu.stream));
        CUDA(cuLaunchKernel(probe, blocks, 1, 1, threads, 1, 1, dynamicBytes, gpu.stream, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, bytes));
        std::vector<bool> used(65536);
        for (const auto& row : rows) used[row[18] & 0xffff] = true;
        predecessors += blocks - std::count(used.begin(), used.end(), true);
        for (const auto& row : rows) {
            ++ctas;
            for (int w = 0; w < kWords; ++w)
                if (summed(w)) total[w] += row[w];
            mask |= row[10];
            if (row[23] < 32) elected |= 1u << row[23];
            longest = std::max(longest, row[22]);
            wrongCtas += row[1] != 0;
            finalWrongCtas += row[4] != 0;
            warp0Off += (row[18] >> 16 & 3) != 0;  // warp 0 off sub-partition 0 (%warpid % 4)
            warp4Off += (row[18] >> 24 & 3) != 0;  // the readers' first warp likewise
            if ((row[1] || row[4] || row[7] || row[13]) && shown < 8) {
                ++shown;
                std::cout << "example launch=" << launch << std::hex << std::setfill('0');
                for (int w = 0; w < kWords; ++w) std::cout << ' ' << kNames[w] << '=' << std::setw(8) << row[w];
                std::cout << std::dec << '\n';
            }
        }
    }
    std::cout << "total ctas=" << ctas << " ctas_wrong=" << wrongCtas << " ctas_final_wrong=" << finalWrongCtas
              << " warp0_off=" << warp0Off << " warp4_off=" << warp4Off << " predecessors=" << predecessors;
    for (int w = 0; w < kWords; ++w)
        if (summed(w)) std::cout << ' ' << kNames[w] << '=' << total[w];
    std::cout << " s_mask=" << std::hex << std::setw(8) << std::setfill('0') << mask << std::dec
              << " longest_ns=" << longest << " elected_lanes=" << std::hex << std::setw(8) << elected << std::dec
              << " words_checked=" << total[0] * 16384ULL << '\n';
    CUDA(cuMemFree(arena));
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return 0;
}
