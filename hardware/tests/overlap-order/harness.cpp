#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <string_view>

using Word = std::uint32_t;
using Clock = std::uint64_t;
using Image = std::array<Word, 4>;

constexpr unsigned lanes = 32;
constexpr unsigned threads = 4 * lanes;
constexpr unsigned laneBytes = 128;
constexpr unsigned groupBytes = 2 * lanes * laneBytes;

struct Sample {
    Image word;
    Word ran, sm, error, pad;

    Clock time(unsigned index) const {
        return Clock(word[index + 1]) << 32 | word[index];
    }
};

struct Lane {
    Sample writer, reader;
};

static_assert(sizeof(Sample) == 32 && sizeof(Lane) == 64);

struct Row {
    std::string name, mode, space;
    bool cross{};
    unsigned offset{}, words{};
    Image expected{};

    bool control() const { return name.find("_relaxed_flag") != std::string::npos; }
    bool visibility() const { return mode == "vis"; }
    bool message() const { return mode == "mp"; }
    bool finalGlobal() const { return mode == "st_st" && space == "global"; }
};

static std::vector<Row> readRows(const char* file) {
    std::ifstream manifest(file);
    std::vector<Row> rows;
    Row row;
    while (manifest >> row.name >> row.mode >> row.space >> row.cross >> row.offset >> row.words) {
        for (auto& word : row.expected) manifest >> word;
        if (!manifest || row.words > row.expected.size()) {
            std::cerr << "Invalid row manifest at " << row.name << '\n';
            std::exit(2);
        }
        rows.push_back(row);
    }
    if (rows.empty() || !manifest.eof()) {
        std::cerr << "Cannot read row manifest " << file << '\n';
        std::exit(2);
    }
    return rows;
}

static void compileJit(const char* source, const char* target) {
    Device device;
    std::ifstream input(source, std::ios::binary);
    std::string ptx{std::istreambuf_iterator<char>(input), {}};
    if (ptx.empty()) {
        std::cerr << "Cannot read " << source << '\n';
        std::exit(2);
    }
    ptx.push_back('\0');
    char errors[8192]{};
    CUjit_option opts[]{CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES, CU_JIT_GENERATE_LINE_INFO};
    void* values[]{errors, reinterpret_cast<void*>(sizeof errors), reinterpret_cast<void*>(1)};
    CUlinkState link{};
    CUDA(cuLinkCreate(3, opts, values, &link));
    CUresult code = cuLinkAddData(link, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(), source, 0, nullptr, nullptr);
    if (code != CUDA_SUCCESS) std::cerr << errors << '\n';
    CUDA(code);
    void* image{};
    std::size_t size{};
    code = cuLinkComplete(link, &image, &size);
    if (code != CUDA_SUCCESS) std::cerr << errors << '\n';
    CUDA(code);
    std::ofstream dump(target, std::ios::binary);
    if (!dump.write(static_cast<const char*>(image), size)) {
        std::cerr << "Cannot write " << target << '\n';
        std::exit(2);
    }
    CUDA(cuLinkDestroy(link));
}

struct Stats {
    std::size_t checked{}, different{}, missing{}, errors{}, colocated{}, unexpected{};
    std::size_t oldAfterIssue{}, freshBeforeIssue{}, badClock{};
    std::vector<Clock> lateStarts, freshEnds;

    void timing(const Lane& lane) {
        const Clock before = lane.writer.time(0);
        const Clock after = lane.writer.time(2);
        const Clock staleStart = lane.reader.time(0);
        const Clock freshDone = lane.reader.time(2);
        if (after < before || freshDone < staleStart) {
            ++badClock;
            return;
        }
        if (freshDone < before) {
            ++freshBeforeIssue;
            return;
        }
        freshEnds.push_back(freshDone - before);
        if (staleStart > after) {
            ++oldAfterIssue;
            lateStarts.push_back(staleStart - after);
        }
    }

    void print(const Row& row) {
        std::cout << row.name << " checked=" << checked << " different=" << different
                  << " missing=" << missing << " setup_errors=" << errors
                  << " same_sm=" << colocated << " unexpected_bytes=" << unexpected;
        if (row.visibility()) {
            std::cout << " stale_start_after_post=" << oldAfterIssue
                      << " fresh_done_before_pre=" << freshBeforeIssue << " bad_clock=" << badClock;
            summary("stale_start_minus_post_ns", lateStarts);
            summary("fresh_done_minus_pre_ns", freshEnds);
        }
        std::cout << std::endl;
    }

    static void summary(const char* name, std::vector<Clock>& times) {
        if (times.empty()) return;
        std::sort(times.begin(), times.end());
        std::cout << ' ' << name << "_p50/p99/max=" << times[times.size() / 2]
                  << '/' << times[(times.size() - 1) * 99 / 100] << '/' << times.back();
    }
};

static bool badBytes(const Image& observed, const Row& row) {
    for (unsigned i = 0; i < row.words; ++i) {
        for (unsigned shift = 0; shift < 32; shift += 8) {
            const Word byte = (observed[i] >> shift) & 0xff;
            if (byte != 0 && byte != ((row.expected[i] >> shift) & 0xff)) return true;
        }
    }
    return false;
}

struct Trial {
    Row row;
    CUfunction kernel{};
    unsigned sharedBytes{};
    Stats stats;

    Trial(const Row& spec, CUmodule module, const Device& gpu) : row(spec) {
        CUDA(cuModuleGetFunction(&kernel, module, row.name.c_str()));
        int optIn{}, perSm{}, reserved{}, staticBytes{}, occupancy{};
        CUDA(cuDeviceGetAttribute(&optIn, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_BLOCK_OPTIN, gpu.dev));
        CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
        CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
        CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, kernel));
        if (optIn <= staticBytes || 2 * (optIn + reserved) <= perSm) {
            std::cerr << "Cannot reserve one CTA per SM for " << row.name << '\n';
            std::exit(2);
        }
        sharedBytes = optIn - staticBytes;
        CUDA(cuFuncSetAttribute(kernel, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, sharedBytes));
        CUDA(cuOccupancyMaxActiveBlocksPerMultiprocessor(&occupancy, kernel, threads, sharedBytes));
        if (occupancy != 1) {
            std::cerr << "Expected one CTA per SM for " << row.name << ", got " << occupancy << '\n';
            std::exit(2);
        }
    }
};

struct Sweep {
    const Device& gpu;
    CUdeviceptr arena{}, out{}, gates{};
    std::vector<Lane> output;
    std::vector<Word> memory;

    explicit Sweep(const Device& device)
        : gpu(device), output(gpu.sms * lanes), memory(gpu.sms * groupBytes / sizeof(Word)) {
        CUDA(cuMemAlloc(&arena, memory.size() * sizeof(Word)));
        CUDA(cuMemAlloc(&out, output.size() * sizeof(Lane)));
        CUDA(cuMemAlloc(&gates, gpu.sms * sizeof(Word)));
    }

    ~Sweep() {
        CUDA(cuMemFree(gates));
        CUDA(cuMemFree(out));
        CUDA(cuMemFree(arena));
    }

    bool launch(Trial& trial, unsigned iteration) {
        Row& row = trial.row;
        Stats& stats = trial.stats;
        const unsigned groups = row.cross ? gpu.sms / 2 : gpu.sms;
        const unsigned grid = row.cross ? groups * 2 : groups;
        CUDA(cuMemsetD8(arena, 0, groups * groupBytes));
        CUDA(cuMemsetD8(out, 0, groups * lanes * sizeof(Lane)));
        CUDA(cuMemsetD32(gates, 0, groups));
        void* args[]{&arena, &out, &gates, &row.offset, &iteration};
        CUDA(cuLaunchCooperativeKernel(trial.kernel, grid, 1, 1, threads, 1, 1,
                                       trial.sharedBytes, gpu.stream, args));
        gpu.wait();
        CUDA(cuMemcpyDtoH(output.data(), out, groups * lanes * sizeof(Lane)));
        if (row.finalGlobal()) CUDA(cuMemcpyDtoH(memory.data(), arena, groups * groupBytes));
        const bool usesReader = row.message() || row.visibility() || (row.mode == "st_st" && row.space == "shared");
        for (unsigned i = 0; i < groups * lanes; ++i) {
            const Lane& lane = output[i];
            if (lane.writer.error || lane.reader.error) {
                ++stats.errors;
                continue;
            }
            if (!lane.writer.ran || (usesReader && !lane.reader.ran)) {
                ++stats.missing;
                continue;
            }
            if (row.cross && lane.reader.sm == lane.writer.sm) {
                ++stats.colocated;
                continue;
            }
            ++stats.checked;
            if (row.visibility()) {
                stats.timing(lane);
                continue;
            }
            Image observed = usesReader ? lane.reader.word : lane.writer.word;
            if (row.finalGlobal()) {
                const unsigned start = (i / lanes * groupBytes + i % lanes * laneBytes) / sizeof(Word);
                std::copy_n(memory.begin() + start, observed.size(), observed.begin());
            }
            if (std::equal(observed.begin(), observed.begin() + row.words, row.expected.begin())) continue;
            ++stats.different;
            const bool unexpected = row.message() && badBytes(observed, row);
            if (unexpected) ++stats.unexpected;
            if (row.control() && !unexpected) continue;
            std::cout << "STOP row=" << row.name << " launch=" << iteration << " group=" << i / lanes
                      << " lane=" << i % lanes << " observed=" << std::hex;
            for (unsigned j = 0; j < row.words; ++j) std::cout << ' ' << observed[j];
            std::cout << " expected=";
            for (unsigned j = 0; j < row.words; ++j) std::cout << ' ' << row.expected[j];
            std::cout << std::dec << std::endl;
            return false;
        }
        return true;
    }
};

int main(int argc, char** argv) {
    if (argc == 4 && std::string_view(argv[1]) == "jit") {
        compileJit(argv[2], argv[3]);
        return 0;
    }
    if (argc != 5) {
        std::cerr << "usage: harness jit SOURCE.ptx JIT.cubin | harness CUBIN MANIFEST REPETITIONS PREFIX\n";
        return 2;
    }
    const unsigned repetitions = std::stoul(argv[3]);
    const std::string_view prefix(argv[4]);
    if (!repetitions) return 2;
    const auto rows = readRows(argv[2]);
    Device gpu;
    int coop{};
    CUDA(cuDeviceGetAttribute(&coop, CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH, gpu.dev));
    if (!coop || gpu.sms < 2) {
        std::cerr << "Need cooperative launch and at least two SMs\n";
        return 2;
    }
    const auto module = loadProbe(argv[1], "");
    Sweep sweep(gpu);
    bool ran = false;
    for (unsigned i = 0; i < rows.size();) {
        const Row& first = rows[i++];
        const Row* second = nullptr;
        if (first.control()) {
            if (i >= rows.size() || !rows[i].message() || rows[i].control()) return 2;
            second = &rows[i++];
        }
        if (first.name.compare(0, prefix.size(), prefix) != 0 &&
            (second == nullptr || second->name.compare(0, prefix.size(), prefix) != 0)) continue;
        ran = true;
        Trial trial(first, module, gpu);
        if (second != nullptr) {
            Trial question(*second, module, gpu);
            for (unsigned launch = 0; launch < repetitions; ++launch) {
                if (!sweep.launch(trial, launch) || !sweep.launch(question, launch)) {
                    trial.stats.print(trial.row);
                    question.stats.print(question.row);
                    return 10;
                }
            }
            question.stats.print(question.row);
        } else {
            for (unsigned launch = 0; launch < repetitions; ++launch) {
                if (!sweep.launch(trial, launch)) {
                    trial.stats.print(trial.row);
                    return 10;
                }
            }
        }
        trial.stats.print(trial.row);
    }
    CUDA(cuModuleUnload(module));
    if (!ran) std::cerr << "No rows match prefix " << prefix << '\n';
    return ran ? 0 : 2;
}
