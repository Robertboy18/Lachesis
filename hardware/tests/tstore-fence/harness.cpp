#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

#ifndef TSTORE_CPU_ONLY
#include "../common/driver.hpp"
#endif

namespace {

constexpr unsigned tileBytes = 16;
constexpr std::uint8_t prefill = 0;
constexpr std::uint8_t sentinel = 255;
using Pattern = std::array<std::uint8_t, tileBytes>;
using Words = std::array<std::uint32_t, tileBytes / 4>;

struct Row {
    std::string name;
    unsigned threads;
    std::size_t floodBytes;
    std::string control;
    std::string timing, fenced, unfenced, timed;
};

unsigned positive(const char* input, unsigned max) {
    const std::string text(input);
    unsigned value{};
    const auto parsed = std::from_chars(text.data(), text.data() + text.size(), value);
    if (parsed.ec != std::errc{} || parsed.ptr != text.data() + text.size() || !value || value > max)
        throw std::runtime_error("out-of-range launch or CTA count: " + text);
    return value;
}

std::vector<Row> readRows(const char* file) {
    std::ifstream input(file);
    std::vector<Row> rows;
    std::set<std::string> seen;
    Row row{};
    while (input >> row.name) {
        if (!(input >> row.threads >> row.floodBytes >> row.control >> row.timing >>
              row.fenced >> row.unfenced >> row.timed) || !row.threads || row.threads > 256 ||
            (row.control != "stale" && row.control != "clean" && row.control != "measure") ||
            (row.timing != "-" && row.timing != "fence" && row.timing != "spin") ||
            (row.timing == "spin" &&
             (!seen.count(row.fenced) || !seen.count(row.unfenced) || !seen.count(row.timed))) ||
            !seen.insert(row.name).second)
            throw std::runtime_error("invalid manifest row: " + row.name);
        rows.push_back(row);
    }
    if (rows.empty() || !input.eof())
        throw std::runtime_error(std::string("cannot read row manifest: ") + file);
    return rows;
}

Pattern pattern(unsigned launch) {
    // Leave headroom for the CTA index in the first two bytes of each word.
    // The other bytes encode the launch, with an offset so every byte changes
    // between consecutive launches.
    Pattern bytes{};
    unsigned digits = launch;
    for (unsigned i = 0; i < bytes.size(); ++i) {
        if (i % 4 < 2) {
            bytes[i] = 1 + (launch + 17 * i) % 191;
            continue;
        }
        const unsigned offset = i == 2 ? 0 : launch % 254;
        bytes[i] = 1 + (digits % 254 + offset + 17 * i) % 254;
        digits /= 254;
    }
    return bytes;
}

Pattern forCta(Pattern bytes, unsigned cta) {
    for (unsigned i = 0; i < bytes.size(); i += 4) {
        bytes[i] += cta % 64;
        bytes[i + 1] += cta / 64;
    }
    return bytes;
}

Words pack(const Pattern& bytes) {
    Words words{};
    for (unsigned i = 0; i < bytes.size(); ++i)
        words[i / 4] |= std::uint32_t(bytes[i]) << (8 * (i % 4));
    return words;
}

struct Counts {
    std::uint64_t checked{}, wrong{}, stale{}, untouched{}, other{};

    void add(const Pattern& expected, const std::uint8_t* got) {
        // R36's unconditional mismatch count, specialized to each byte.
        for (std::size_t i = 0; i < expected.size(); ++i) {
            const auto value = got[i];
            const bool mismatch = value != expected[i];
            wrong += mismatch;
            stale += mismatch && value == prefill;
            untouched += mismatch && value == sentinel;
            other += mismatch && value != prefill && value != sentinel;
        }
        checked += expected.size();
    }
};

struct Readback {
    const std::uint8_t* bytes;
    const std::uint64_t* cycles;
};

struct Result {
    Counts counts;
    std::uint64_t cycleSamples{}, minCycles{}, maxCycles{}, staleAtBudget{};
    bool valid{};
};

template<typename Launch>
Result sample(const Row& row, unsigned launches, unsigned ctas, std::uint64_t budget, Launch launch) {
    Result result;
    auto& counts = result.counts;
    for (unsigned i = 0; i < launches; ++i) {
        const auto base = pattern(i);
        const auto readback = launch(base);
        for (unsigned cta = 0; cta < ctas; ++cta) {
            const auto priorStale = counts.stale;
            counts.add(forCta(base, cta), readback.bytes + std::size_t(cta) * tileBytes);
            if (readback.cycles && readback.cycles[cta]) {
                const auto cycles = readback.cycles[cta];
                if (!result.cycleSamples++ || cycles < result.minCycles) result.minCycles = cycles;
                result.maxCycles = std::max(result.maxCycles, cycles);
                if (budget && cycles >= budget) result.staleAtBudget += counts.stale - priorStale;
            }
        }
    }
    result.valid = counts.untouched == 0 && counts.other == 0 &&
        (row.timing == "-" || result.cycleSamples == std::uint64_t(launches) * ctas) &&
        (row.control != "stale" || counts.stale == counts.checked) &&
        (row.control != "clean" || counts.wrong == 0);
    std::cout << "row=" << row.name << " threads=" << row.threads << " ctas=" << ctas
              << " launches=" << launches << " bytes_checked=" << counts.checked
              << " stale_bytes=" << counts.stale << " wrong_bytes=" << counts.wrong
              << " untouched_bytes=" << counts.untouched << " other_bytes=" << counts.other
              << " control=" << row.control << " data_check=" << (result.valid ? "pass" : "fail");
    if (row.timing != "-")
        std::cout << " timing=" << row.timing << " cycle_samples=" << result.cycleSamples
                  << " min_cycles=" << result.minCycles << " max_cycles=" << result.maxCycles;
    if (row.timing == "spin")
        std::cout << " spin_budget=" << budget << " stale_bytes_at_budget=" << result.staleAtBudget;
    std::cout << std::endl;
    return result;
}

const char* grade(bool calibrated, const Result& fenced, const Result& unfenced,
                  const Result& timed, const Result& spin) {
    if (!calibrated) return "calibration_failed";
    if (!fenced.valid || !unfenced.valid || !timed.valid || !spin.valid) return "invalid_data";
    if (fenced.counts.stale) return "plain_fence_stale";
    if (timed.counts.stale) return "timed_fence_stale";
    if (!unfenced.counts.stale) return "unfenced_zero";
    if (!spin.staleAtBudget) return "no_stale_spin_at_fence_bound";
    return "beyond_delay_candidate";
}

template<typename Prepare>
bool measureRows(const std::vector<Row>& rows, unsigned launches, unsigned ctas, Prepare prepare) {
    std::map<std::string, Result> results;
    bool valid = true, calibrated = true;
    for (const auto& row : rows) {
        const auto budget = row.timing == "spin" ? results.at(row.timed).maxCycles : 0;
        const auto result = sample(row, launches, ctas, budget, prepare(row, budget));
        valid &= result.valid;
        if (row.control != "measure") calibrated &= result.valid;
        results.emplace(row.name, result);
    }
    for (const auto& row : rows) {
        if (row.timing != "spin") continue;
        const auto verdict = grade(calibrated, results.at(row.fenced), results.at(row.unfenced),
                                   results.at(row.timed), results.at(row.name));
        std::cout << "comparison=" << row.fenced << " unfenced=" << row.unfenced
                  << " timed=" << row.timed << " spin=" << row.name << " grade=" << verdict
                  << " sass_review=required" << std::endl;
    }
    return valid;
}

#ifdef TSTORE_CPU_ONLY

int dryRun(const std::vector<Row>& rows, unsigned launches, unsigned ctas) {
    const auto first = pattern(0);
    auto mixed = first;
    mixed[0] = prefill;
    mixed[1] = sentinel;
    mixed[2] = pattern(1)[2];
    Counts test;
    test.add(first, mixed.data());
    if (test.checked != tileBytes || test.wrong != 3 || test.stale != 1 ||
        test.untouched != 1 || test.other != 1)
        throw std::runtime_error("byte counting self-check failed");
    const auto foreign = forCta(first, 65);
    Counts crossCta;
    crossCta.add(first, foreign.data());
    if (crossCta.wrong != 8 || crossCta.other != 8)
        throw std::runtime_error("foreign CTA tile self-check failed");

    std::vector<std::uint8_t> result(std::size_t(ctas) * tileBytes);
    std::vector<std::uint64_t> elapsed(ctas);
    std::set<Pattern> patterns;
    std::cout << "mode=cpu-dry-run synthetic=1\n";
    Pattern previous{};
    for (unsigned i = 0; i < launches; ++i) {
        const auto expected = pattern(i);
        if (!patterns.insert(expected).second)
            throw std::runtime_error("launch pattern repeated");
        const auto words = pack(expected);
        for (unsigned j = 0; j < tileBytes; ++j) {
            if (((words[j / 4] >> (8 * (j % 4))) & 255) != expected[j] ||
                expected[j] == prefill || expected[j] == sentinel ||
                (i && expected[j] == previous[j]))
                throw std::runtime_error("launch pattern or word packing self-check failed");
        }
        previous = expected;
    }
    const auto maxBase = pattern(190);
    const auto words = pack(maxBase);
    for (unsigned cta = 0; cta < 4096; ++cta) {
        const auto tile = forCta(maxBase, cta);
        auto mixedWords = words;
        for (auto& word : mixedWords) word += (cta & 63) + ((cta >> 6) << 8);
        if (pack(tile) != mixedWords || std::find(tile.begin(), tile.end(), sentinel) != tile.end() ||
            std::find(tile.begin(), tile.end(), prefill) != tile.end())
            throw std::runtime_error("CTA pattern self-check failed");
    }
    const bool valid = measureRows(rows, launches, ctas, [&](const Row& row, std::uint64_t budget) {
        const bool shortSpin = row.name == "cross_shared_issuer_after_matched_spin";
        return [&, budget, shortSpin](const Pattern& base) {
            for (unsigned cta = 0; cta < ctas; ++cta) {
                auto tile = row.control == "stale" ? Pattern{} : forCta(base, cta);
                if (cta == 0 && (shortSpin || row.name == "cross_shared_unfenced" ||
                                 row.name == "cross_shared_writer_before_matched_spin"))
                    tile[0] = prefill;
                std::copy(tile.begin(), tile.end(), result.begin() + std::size_t(cta) * tileBytes);
                elapsed[cta] = (budget ? budget : 100) + cta;
                if (shortSpin && cta == 0) --elapsed[cta];
            }
            return Readback{result.data(), row.timing == "-" ? nullptr : elapsed.data()};
        };
    });
    return valid ? 0 : 3;
}

#else

int run(const std::vector<Row>& rows, unsigned launches, unsigned ctas,
        const char* image, const char* jitCubin) {
    Device gpu;
    char name[128]{};
    CUDA(cuDeviceGetName(name, sizeof name, gpu.dev));
    if (std::string(name).find("B300") == std::string::npos)
        throw std::runtime_error("this probe requires a B300");

    const auto module = loadProbe(image, jitCubin);
    const auto size = std::size_t(ctas) * tileBytes;
    const auto largestFlood = std::max_element(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
        return a.floodBytes < b.floodBytes;
    })->floodBytes;
    const auto timingSize = std::size_t(ctas) * sizeof(std::uint64_t);
    CUdeviceptr out{}, flood{}, timing{};
    void* result = nullptr;
    void* elapsed = nullptr;
    CUDA(cuMemAlloc(&out, size));
    if (largestFlood) CUDA(cuMemAlloc(&flood, std::size_t(ctas) * largestFlood));
    CUDA(cuMemAllocHost(&result, size));
    CUDA(cuMemAlloc(&timing, timingSize));
    CUDA(cuMemAllocHost(&elapsed, timingSize));

    // The tiled map setup is the UINT32 case from tmap-bounds. It is passed
    // by value in .param, so there is no separately published global map.
    CUtensorMap map{};
    const cuuint64_t dims[]{4, ctas}, strides[]{tileBytes};
    const cuuint32_t box[]{4, 1}, steps[]{1, 1};
    CUDA(cuTensorMapEncodeTiled(&map, CU_TENSOR_MAP_DATA_TYPE_UINT32, 2,
                                reinterpret_cast<void*>(out), dims, strides, box, steps,
                                CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
                                CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));

    const bool valid = measureRows(rows, launches, ctas, [&](const Row& row, std::uint64_t budget) {
        CUfunction kernel{};
        CUDA(cuModuleGetFunction(&kernel, module, row.name.c_str()));
        std::cout << "starting row=" << row.name << std::endl;
        const bool timed = row.timing != "-";
        return [&, kernel, timed, budget](const Pattern& base) {
            auto words = pack(base);
            auto delay = budget;
            void* args[]{&map, &words[0], &words[1], &words[2], &words[3], &flood, &timing, &delay};
            CUDA(cuMemsetD8Async(out, sentinel, size, gpu.stream));
            if (timed) CUDA(cuMemsetD8Async(timing, 0, timingSize, gpu.stream));
            CUDA(cuLaunchKernel(kernel, ctas, 1, 1, row.threads, 1, 1, 0, gpu.stream, args, nullptr));
            CUDA(cuMemcpyDtoHAsync(result, out, size, gpu.stream));
            if (timed) CUDA(cuMemcpyDtoHAsync(elapsed, timing, timingSize, gpu.stream));
            gpu.wait();
            return Readback{static_cast<const std::uint8_t*>(result),
                            timed ? static_cast<const std::uint64_t*>(elapsed) : nullptr};
        };
    });
    CUDA(cuMemFreeHost(elapsed));
    CUDA(cuMemFree(timing));
    CUDA(cuMemFreeHost(result));
    if (flood) CUDA(cuMemFree(flood));
    CUDA(cuMemFree(out));
    CUDA(cuModuleUnload(module));
    return valid ? 0 : 3;
}

#endif

} // namespace

int main(int argc, char** argv) {
    try {
#ifdef TSTORE_CPU_ONLY
        if (argc != 4) throw std::runtime_error("usage: dry-run ROWS LAUNCHES CTAS");
        return dryRun(readRows(argv[1]), positive(argv[2], 1000000), positive(argv[3], 4096));
#else
        if (argc != 6) throw std::runtime_error("usage: harness ROWS LAUNCHES CTAS IMAGE JIT_CUBIN");
        return run(readRows(argv[1]), positive(argv[2], 1000000), positive(argv[3], 4096), argv[4], argv[5]);
#endif
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
