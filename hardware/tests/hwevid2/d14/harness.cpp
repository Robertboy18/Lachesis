#include "driver.hpp"

#include <array>
#include <cstdint>

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: harness probe.cubin test-acquire|try-acquire|test-relaxed\n";
        return 2;
    }
    const std::string mode = argv[2];
    const bool relaxed = mode == "test-relaxed";
    if (!relaxed && mode != "test-acquire" && mode != "try-acquire") return 2;

    const Device gpu;
    const CUmodule module = loadProbe(argv[1], "");
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));

    struct Record {
        std::array<std::uint32_t, 8> words;
        std::uint64_t published, lastFalsePoll;
    };
    static_assert(sizeof(Record) == 48);
    constexpr unsigned launches = 8;
    std::vector<Record> rows(2 * gpu.sms);
    const auto bytes = rows.size() * sizeof(Record);
    CUdeviceptr out{};
    CUDA(cuMemAlloc(&out, bytes));

    bool failed = false;
    for (std::uint64_t delay : {0, 2048, 8192}) {
        std::array<unsigned, 8> totals{};
        unsigned afterPublication = 0;
        unsigned seedTimeouts = 0;
        for (unsigned launch = 0; launch < launches; ++launch) {
            CUDA(cuMemsetD32Async(out, UINT32_MAX, bytes / 4, gpu.stream));
            void* args[]{&out, &delay};
            CUDA(cuLaunchKernel(probe, gpu.sms, 1, 1, 64, 1, 1, 0, gpu.stream, args, nullptr));
            gpu.wait();
            CUDA(cuMemcpyDtoH(rows.data(), out, bytes));

            for (std::size_t idx = 0; idx < rows.size(); ++idx) {
                const unsigned phase = idx % 2;
                const auto& [words, published, lastFalsePoll] = rows[idx];
                const auto& [answer, polls, first, last, misses, reply, replyPolls, controls] = words;
                const bool controlsValid = phase == 0 && controls <= 3;
                const bool early = controlsValid && (controls & 1);
                const bool seedTimeout = controlsValid && (controls & 2);
                const bool missing = answer > 1 || reply > 1 || (phase == 0 && !controlsValid);
                const bool readyTimeout = answer == 0;
                const auto offeredCycles = readyTimeout && lastFalsePoll != UINT64_MAX && lastFalsePoll > published ?
                    lastFalsePoll - published : 0;
                afterPublication += offeredCycles > 0;
                const bool replyTimeout = reply == 0;
                const bool stale = answer == 1 && first != phase + 1;
                const bool neverSeen = answer == 1 && last != phase + 1;
                const bool error = early || seedTimeout || missing || readyTimeout || replyTimeout || neverSeen || (!relaxed && stale);
                seedTimeouts += seedTimeout;
                totals[0] += early;
                totals[1] += missing;
                totals[2] += readyTimeout;
                totals[3] += replyTimeout;
                totals[4] += answer == 1 && polls != 0;
                totals[5] += stale;
                totals[6] += neverSeen;
                totals[7] += error;
                if (error && totals[7] <= 4) {
                    std::cout << "launch=" << launch << " cta=" << idx / 2 << " phase=" << phase
                              << " answer=" << answer << " fresh_controls=" << controls << " polls=" << polls
                              << " first=" << first << " last=" << last << " misses=" << misses
                              << " reply=" << reply << " reply_polls=" << replyPolls
                              << " offered_cycles_at_last_false=" << offeredCycles << '\n';
                }
            }
        }
        const auto [early, missing, readyTimeout, replyTimeout, retried, stale, neverSeen, errors] = totals;
        std::cout << "mode=" << mode << " delay=" << delay << " phases=" << launches * rows.size()
                  << " early=" << early << " seed_timeout=" << seedTimeouts << " missing=" << missing
                  << " ready_timeout=" << readyTimeout
                  << " false_after_publication=" << afterPublication
                  << " reply_timeout=" << replyTimeout << " ready_retried=" << retried
                  << " first_stale=" << stale << " final_stale=" << neverSeen << " errors=" << errors << std::endl;
        failed |= errors != 0;
    }
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return failed ? 1 : 0;
}
