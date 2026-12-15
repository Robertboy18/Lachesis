#include "cases.hpp"
#ifndef CPU_ONLY
#include "driver.hpp"
#endif

#include <algorithm>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

namespace {
constexpr unsigned Header = 4;
constexpr Word Unwritten = 0xffffffff;

struct Site {
    unsigned process, launch, cta, pass;
    Word sm, base;
};

struct Sample {
    Word word;
    Site site;
};

std::ostream& hex(std::ostream& out, Word word) {
    return out << "0x" << std::hex << std::setw(8) << std::setfill('0') << word << std::dec;
}

std::ostream& operator<<(std::ostream& out, Sample sample) {
    const auto s = sample.site;
    return hex(out, sample.word) << '@' << s.process << ':' << s.launch << ':' << s.cta << ':'
                                 << s.pass << ':' << s.sm << ':' << s.base;
}

struct Cell {
    std::optional<Sample> first;
    std::map<Word, Site> others;
    std::optional<std::array<Sample, 2>> withinCta, withinLaunch;
    std::uint64_t wrong = 0;

    void add(Sample current, const Word* ctaFirst, const Word* launchFirst,
             Site launchSite, std::optional<Word> expected) {
        if (!first) first = current;
        if (first->word != current.word) others.try_emplace(current.word, current.site);
        wrong += expected && *expected != current.word;

        if (!withinCta && *ctaFirst != current.word) {
            Site other = current.site;
            other.pass = 0;
            withinCta = {{{*ctaFirst, other}, current}};
        }
        if (!withinLaunch && *launchFirst != current.word)
            withinLaunch = {{{*launchFirst, launchSite}, current}};
    }
};

struct Trial {
    Format format;
    bool useD, calibration;
    Input fixed, alternate;

    Trial(Format format, bool useD, bool calibration)
        : format(format), useD(useD), calibration(calibration), fixed(operands(format, useD, calibration)),
          alternate(calibration ? operands(format, useD, calibration, true) : fixed) {
        if (!calibration) return;
        if (fixed.c != alternate.c || fixed.ab[0] == alternate.ab[0] ||
            !std::equal(fixed.ab.begin() + 1, fixed.ab.end(), alternate.ab.begin() + 1))
            throw std::runtime_error("calibration must change precisely A[0,0]");
    }

    const Input& at(unsigned launch) const {
        return calibration && launch % 2 ? alternate : fixed;
    }
};

void print_pair(std::ostream& out, const std::optional<std::array<Sample, 2>>& pair) {
    if (pair) out << (*pair)[0] << ',' << (*pair)[1];
    else out << '-';
}

void write_cells(std::ostream& out, const Trial& trial, const std::vector<Cell>& cells, std::uint64_t samples) {
    for (unsigned i = 0; i < Cells; ++i) {
        const auto& cell = cells[i];
        const auto expected = trial.fixed.expected[i], alternate = trial.alternate.expected[i];
        out << trial.format.name << '\t' << trial.useD << '\t' << (trial.calibration ? "calibration" : "fixed")
            << '\t' << i / N << '\t' << i % N << '\t';
        if (expected) hex(out, *expected);
        else out << "open";
        if (alternate != expected) hex(out << ',', *alternate);
        out << '\t' << samples << '\t' << cell.wrong << '\t' << cell.others.empty() << '\t' << *cell.first;
        for (auto [word, site] : cell.others) out << ',' << Sample{word, site};
        print_pair(out << '\t', cell.withinCta);
        print_pair(out << '\t', cell.withinLaunch);
        out << '\n';
    }
}

template<class Runner>
bool collect(std::ostream& out, Runner& run, unsigned launches, unsigned process,
             unsigned blocks, unsigned passes) {
    out << "format\tenable_input_d\tcase\trow\tcol\texpected\tsamples\twrong\tone_word\twords"
           "\twithin_cta\twithin_launch\n";
    std::vector<Word> words(blocks * (Header + passes * Cells));
    bool valid = true;
    for (auto format : Formats) {
        for (bool useD : {false, true}) {
            for (bool calibration : {true, false}) {
                Trial trial(format, useD, calibration);
                run.prepare(trial);
                std::vector<Cell> cells(Cells);
                std::set<Word> sms;
                for (unsigned launch = 0; launch < launches; ++launch) {
                    run.launch(trial, launch, words);
                    const auto& expected = trial.at(launch).expected;
                    const auto* launchFirst = words.data() + blocks * Header;
                    const Site launchSite{process, launch, 0, 0, words[0], words[1]};
                    for (unsigned cta = 0; cta < blocks; ++cta) {
                        const auto* header = &words[cta * Header];
                        if (header[0] == Unwritten || header[1] > 448 || header[1] % 32)
                            throw std::runtime_error("missing or invalid SM / TMEM header");
                        sms.insert(header[0]);
                        const auto* ctaFirst = launchFirst + cta * passes * Cells;
                        for (unsigned pass = 0; pass < passes; ++pass) {
                            const auto* tile = ctaFirst + pass * Cells;
                            const Site site{process, launch, cta, pass, header[0], header[1]};
                            for (unsigned i = 0; i < Cells; ++i)
                                cells[i].add({tile[i], site}, ctaFirst + i, launchFirst + i, launchSite,
                                             expected[i]);
                        }
                    }
                }
                write_cells(out, trial, cells, std::uint64_t{launches} * blocks * passes);
                const auto wrong = std::count_if(cells.begin(), cells.end(), [](const Cell& c) { return c.wrong != 0; });
                const auto different = std::count_if(cells.begin(), cells.end(), [](const Cell& c) { return !c.others.empty(); });
                const bool calibrationOk = !calibration || different == N;
                valid &= !wrong && calibrationOk && sms.size() >= 4;
                std::cout << "format=" << format.name << " enable_input_d=" << useD
                          << " case=" << (calibration ? "calibration" : "fixed") << " process=" << process
                          << " launches=" << launches << " blocks=" << blocks << " passes=" << passes << " sms=";
                for (auto sm : sms) std::cout << sm << ',';
                std::cout << " different=" << different << " wrong_cells=" << wrong
                          << " calibration_ok=" << calibrationOk << std::endl;
            }
        }
    }
    return valid;
}

struct DryRun {
    unsigned blocks, passes;
    std::string fixture;
    void prepare(const Trial&) const {}

    void launch(const Trial& trial, unsigned launch, std::vector<Word>& words) const {
        const auto& input = trial.at(launch);
        for (unsigned b = 0; b < blocks; ++b) {
            words[b * Header] = b;
            words[b * Header + 1] = 0;
            for (unsigned p = 0; p < passes; ++p) {
                Word* dest = words.data() + blocks * Header + (b * passes + p) * Cells;
                for (unsigned i = 0; i < Cells; ++i)
                    dest[i] = input.expected[i].value_or(0x7fffffff);
                if (!trial.calibration) {
                    const bool onePass = b == 1 && p == 1 && launch == 1;
                    if (fixture == "process" || (onePass && fixture == "open"))
                        dest[4 * N + 4] = 0x7fc01234;
                    if (onePass && fixture == "wrong") dest[0] ^= 1;
                }
            }
        }
    }
};

#ifndef CPU_ONLY
struct GpuRun {
    static constexpr unsigned Threads = 128;
    Device gpu;
    CUmodule module;
    CUfunction probe{};
    CUdeviceptr ab{}, c{}, output{};
    unsigned blocks, passes, shared;

    GpuRun(const char* file, const char* jit, unsigned blocks, unsigned passes)
        : module(loadProbe(file, jit)), blocks(blocks), passes(passes) {
        CUDA(cuModuleGetFunction(&probe, module, "probe"));
        int perSm{}, staticBytes{}, reserved{};
        CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
        CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
        CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
        shared = perSm / 2 + 1024;
        if (shared < 16396 || 2 * (shared + staticBytes + reserved) <= static_cast<unsigned>(perSm))
            throw std::runtime_error("shared footprint does not establish a one-CTA-per-SM maximum");
        CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, shared));
        CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100));
        std::cout << "dynamic_shared=" << shared << " static_shared=" << staticBytes
                  << " shared_per_sm=" << perSm << " reserved_shared=" << reserved << std::endl;
        CUDA(cuMemAlloc(&ab, sizeof(Input::ab)));
        CUDA(cuMemAlloc(&c, sizeof(Tile)));
        CUDA(cuMemAlloc(&output, blocks * (Header + passes * Cells) * sizeof(Word)));
    }

    ~GpuRun() {
        CUDA(cuMemFree(output));
        CUDA(cuMemFree(c));
        CUDA(cuMemFree(ab));
        CUDA(cuModuleUnload(module));
    }

    void prepare(const Trial& trial) const {
        CUDA(cuMemcpyHtoD(ab, trial.fixed.ab.data(), sizeof(Input::ab)));
        CUDA(cuMemcpyHtoD(c, trial.fixed.c.data(), sizeof(Tile)));
    }

    void launch(const Trial& trial, unsigned launch, std::vector<Word>& words) {
        // The legacy-stream upload precedes the launch on Device's blocking stream.
        if (trial.calibration) CUDA(cuMemcpyHtoD(ab, trial.at(launch).ab.data(), sizeof(Half)));
        CUDA(cuMemsetD32Async(output, Unwritten, blocks * Header, gpu.stream));
        Word inst = trial.format.idesc, accum = trial.useD;
        void* args[]{&ab, &c, &output, &inst, &accum, &passes};
        CUDA(cuLaunchKernel(probe, blocks, 1, 1, Threads, 1, 1, shared, gpu.stream, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(words.data(), output, words.size() * sizeof(Word)));
    }
};
#endif

unsigned number(const char* arg, unsigned lo, unsigned hi) {
    std::size_t end{};
    const auto value = std::stoul(arg, &end);
    if (arg[end] || value < lo || value > hi) throw std::runtime_error(std::string("out of range: ") + arg);
    return value;
}
}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 8) {
            std::cerr << "usage: harness PTX_OR_CUBIN JIT_CUBIN TSV LAUNCHES PROCESS CTAS PASSES\n"
                         "       harness --dry-run stable|open|process|wrong TSV LAUNCHES PROCESS CTAS PASSES\n";
            return 2;
        }
        const auto launches = number(argv[4], 2, 100000);
        const auto process = number(argv[5], 0, 999);
        const auto blocks = number(argv[6], 4, 512);
        const auto passes = number(argv[7], 2, 16);
        std::ofstream tsv(argv[3]);
        tsv.exceptions(std::ios::failbit | std::ios::badbit);
        bool valid;
        if (std::string(argv[1]) == "--dry-run") {
            DryRun run{blocks, passes, argv[2]};
            if (run.fixture != "stable" && run.fixture != "open" && run.fixture != "process" && run.fixture != "wrong")
                throw std::runtime_error("unknown dry-run fixture");
            valid = collect(tsv, run, launches, process, blocks, passes);
        } else {
#ifdef CPU_ONLY
            throw std::runtime_error("CPU-only harness needs --dry-run");
#else
            if (launches < 1000) throw std::runtime_error("GPU runs need at least 1000 launches");
            GpuRun run(argv[1], argv[2], blocks, passes);
            valid = collect(tsv, run, launches, process, blocks, passes);
#endif
        }
        tsv.close();
        return valid ? 0 : 3;  // Complete report with failed controls or SM coverage.
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
