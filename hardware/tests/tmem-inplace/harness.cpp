#include "../common/driver.hpp"

#include <algorithm>
#include <array>
#include <set>
#include <utility>
#include <cstdint>
#include <iomanip>

// HWDEALLOC1's optional runtime harness.  The probe has five warps (160 threads), so this
// is deliberately separate from tmem-lane's eight-warp harness.  Arguments after the two
// module names match common/run.inc: per-SM CTA count, threads, blocks, launches, trips, the
// readers' hold before their last load and warp 0's hold before the free (both ns).  In the
// calibration a CTA frees at warp 0's hold, its queued successor is granted the columns and
// stores its tag, and the CTA's readers load at their hold; the successor, running the same
// code, frees about warp 0's hold after its grant.  So warp 0's hold must exceed half the
// readers' (the successor still owns the columns at that load) and fall short of the readers'
// by more than the successor's grant-to-store time (run.sh: 12000 of 20000).  A CTA is counted
// as a queued successor when its alloc waited at least half the readers' hold (word4), which
// only a CTA waiting for its predecessor's free does; sm_handoffs counts the launches and SMs
// with one.
int main(int argc, char** argv) {
    if (argc != 10) {
        std::cerr << "usage: harness probe jit.cubin per_sm threads blocks launches trips hold whold\n";
        return 2;
    }
    const int perSmCtas = std::stoi(argv[3]);
    const int threads = std::stoi(argv[4]);
    int blocks = std::stoi(argv[5]);
    const int launches = std::stoi(argv[6]);
    const unsigned trips = std::stoul(argv[7]);
    const unsigned hold = std::stoul(argv[8]);
    const unsigned whold = std::stoul(argv[9]);
    if (perSmCtas != 2 || threads != 160 || blocks < 0 || blocks > 8192 || launches < 1 || launches > 100000) return 2;

    const Device gpu;
    if (!blocks) blocks = 2 * gpu.sms;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));

    int perSm{}, staticBytes{}, reserved{}, regs{}, regsPerSm{};
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
    CUDA(cuDeviceGetAttribute(&regsPerSm, CU_DEVICE_ATTRIBUTE_MAX_REGISTERS_PER_MULTIPROCESSOR, gpu.dev));
    CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
    CUDA(cuFuncGetAttribute(&regs, CU_FUNC_ATTRIBUTE_NUM_REGS, probe));
    const unsigned dynamicBytes = perSm / 3 + 1024;
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamicBytes));
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100));
    const long footprint = (dynamicBytes + staticBytes + 127L) / 128 * 128 + reserved;
    const long ctaRegs = (threads / 32) * ((regs * 32L + 255) / 256 * 256);
    std::cout << "per_sm=2 blocks=" << blocks << " threads=" << threads << " launches=" << launches
              << " trips=" << trips << " hold_ns=" << hold << " whold_ns=" << whold
              << " dynamic_shared=" << dynamicBytes
              << " static_shared=" << staticBytes << " reserved_shared=" << reserved << " cta_footprint=" << footprint
              << " shared_per_sm=" << perSm << " regs=" << regs << " cta_regs=" << ctaRegs
              << " regs_per_sm=" << regsPerSm << " carveout=100\n";
    if (dynamicBytes < 36 * 1024 || 2 * footprint > perSm || 3 * footprint <= perSm || 2 * ctaRegs > regsPerSm) return 2;

    using Row = std::array<std::uint32_t, 8>;
    std::vector<Row> rows(blocks);
    const std::size_t bytes = rows.size() * sizeof(Row);
    CUdeviceptr out{};
    CUDA(cuMemAlloc(&out, bytes));
    void* args[]{&out, const_cast<unsigned*>(&trips), const_cast<unsigned*>(&hold), const_cast<unsigned*>(&whold)};
    std::array<unsigned long long, 8> total{};
    unsigned long long ctas = 0, badCtas = 0, foreignCtas = 0, queued = 0, shown = 0;
    std::uint32_t maxWait = 0;
    std::set<std::pair<int, std::uint32_t>> handoffs;
    for (int launch = 0; launch < launches; ++launch) {
        CUDA(cuMemsetD32Async(out, 0, bytes / 4, gpu.stream));
        CUDA(cuLaunchKernel(probe, blocks, 1, 1, threads, 1, 1, dynamicBytes, gpu.stream, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rows.data(), out, bytes));
        for (const auto& row : rows) {
            ++ctas;
            for (int w = 0; w < 8; ++w) total[w] += row[w];
            badCtas += row[1] != 0;
            foreignCtas += row[2] != 0;
            queued += row[4] >= hold / 2;
            if (row[4] >= hold / 2) handoffs.insert({launch, row[5]});
            maxWait = std::max(maxWait, row[4]);
            if ((row[1] || row[2]) && shown++ < 8) {
                std::cout << "example launch=" << launch << std::hex << std::setfill('0');
                for (int w = 0; w < 8; ++w) std::cout << ' ' << std::setw(8) << row[w];
                std::cout << std::dec << '\n';
            }
        }
    }
    std::cout << "total ctas=" << ctas << " ctas_bad=" << badCtas << " ctas_foreign=" << foreignCtas
              << " ctas_queued=" << queued << " sm_handoffs=" << handoffs.size() << " alloc_wait_max_ns=" << maxWait;
    for (int w = 0; w < 8; ++w) std::cout << " word" << w << '=' << total[w];
    std::cout << "\n";
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return 0;
}
