#include <mpfr.h>
#include <omp.h>

#include <algorithm>
#include <bit>
#include <cerrno>
#include <cinttypes>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <limits>
#include <map>
#include <stdexcept>
#include <system_error>
#include <vector>

#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>

using Word = uint32_t;
constexpr Word sign = 0x80000000;
constexpr Word magnitudeMask = sign - 1;
constexpr Word infinity = 0x7f800000;
constexpr Word minNormal = 0x00800000;
constexpr Word one = 0x3f800000;
constexpr uint64_t words = 1ull << 32;
constexpr uint64_t bytes = words * sizeof(Word);
constexpr double limit = 0x1p-11;

static_assert(std::endian::native == std::endian::little);
static_assert(sizeof(float) == sizeof(Word) && std::numeric_limits<float>::is_iec559);
static_assert(sizeof(size_t) >= 8);
static_assert(std::numeric_limits<double>::digits == 53);

static double number(Word word) { return std::bit_cast<float>(word); }

struct Image {
    const Word* data;

    explicit Image(const char* path) {
        const int fd = open(path, O_RDONLY);
        if (fd < 0) throw std::system_error(errno, std::generic_category(), "open image");
        struct stat status{};
        const int statResult = fstat(fd, &status);
        const int statError = errno;
        if (statResult || !S_ISREG(status.st_mode) || uint64_t(status.st_size) != bytes) {
            close(fd);
            if (statResult)
                throw std::system_error(statError, std::generic_category(), "stat image");
            throw std::runtime_error("each capture must be a regular file of 17179869184 bytes");
        }
        void* address = mmap(nullptr, bytes, PROT_READ, MAP_PRIVATE, fd, 0);
        const int mapError = errno;
        close(fd);
        if (address == MAP_FAILED)
            throw std::system_error(mapError, std::generic_category(), "map image");
        data = static_cast<const Word*>(address);
    }

    Image(const Image&) = delete;
    Image& operator=(const Image&) = delete;
    ~Image() { munmap(const_cast<Word*>(data), bytes); }
};

struct Bounds {
    double low;
    double high;
};

struct Directed {
    mpfr_t low;
    mpfr_t high;

    Directed() { mpfr_inits2(80, low, high, static_cast<mpfr_ptr>(nullptr)); }
    ~Directed() { mpfr_clears(low, high, static_cast<mpfr_ptr>(nullptr)); }

    void precision(mpfr_prec_t bits) {
        mpfr_set_prec(low, bits);
        mpfr_set_prec(high, bits);
    }
};

struct Reference {
    // The exact positive tanh lies at anchor * (1 - delta), delta in this interval.
    double anchor;
    Bounds delta;
    Word rounded;
};

struct Sample {
    Word input;
    Word output;

    Word magnitude() const { return input & magnitudeMask; }
    Word oriented() const { return output ^ (input & sign); }
};

class Oracle {
    Directed tanhBounds;
    Directed errorA;
    Directed errorB;
    mpfr_t operand;

    void tanh(Word magnitude, mpfr_prec_t bits) {
        tanhBounds.precision(bits);
        mpfr_set_d(operand, number(magnitude), MPFR_RNDN);
        mpfr_tanh(tanhBounds.low, operand, MPFR_RNDD);
        mpfr_set(tanhBounds.high, tanhBounds.low, MPFR_RNDN);
        mpfr_nextabove(tanhBounds.high);
    }

    void exactError(Sample sample, Directed& error, mpfr_prec_t bits) {
        error.precision(bits);
        const double result = number(sample.oriented());
        if (result == 0 || std::isinf(result)) {
            mpfr_set_d(error.low, result == 0 ? 1.0 : INFINITY, MPFR_RNDN);
            mpfr_set(error.high, error.low, MPFR_RNDN);
            return;
        }

        tanh(sample.magnitude(), bits);
        mpfr_set_d(operand, result, MPFR_RNDN);
        const bool positive = result > 0;
        mpfr_div(error.low, operand, positive ? tanhBounds.high : tanhBounds.low, MPFR_RNDD);
        mpfr_div(error.high, operand, positive ? tanhBounds.low : tanhBounds.high, MPFR_RNDU);
        mpfr_sub_ui(error.low, error.low, 1, MPFR_RNDD);
        mpfr_sub_ui(error.high, error.high, 1, MPFR_RNDU);
        if (mpfr_sgn(error.high) <= 0) {
            mpfr_swap(error.low, error.high);
            mpfr_neg(error.low, error.low, MPFR_RNDN);
            mpfr_neg(error.high, error.high, MPFR_RNDN);
        } else if (mpfr_sgn(error.low) < 0) {
            mpfr_neg(error.low, error.low, MPFR_RNDN);
            if (mpfr_cmp(error.low, error.high) > 0)
                mpfr_set(error.high, error.low, MPFR_RNDN);
            mpfr_set_zero(error.low, 1);
        }
    }

public:
    Oracle() { mpfr_init2(operand, 53); }
    ~Oracle() { mpfr_clear(operand); }

    Reference reference(Word magnitude) {
        const double x = number(magnitude);
        if (x <= 0x1p-12) {
            // Integrating s - s^3/3 <= tanh(s) <= s gives these bounds on delta.
            const double square = x * x;
            const double third = square / 3;
            return {x, {third * (1 - 0x1p-51) - square * square / 6,
                        third * (1 + 0x1p-51)}, magnitude};
        }
        if (x >= 16) return {1, {0, 0x1p-44}, one};

        for (mpfr_prec_t bits = 80;; bits *= 2) {
            tanh(magnitude, bits);
            const float low = mpfr_get_flt(tanhBounds.low, MPFR_RNDN);
            const float high = mpfr_get_flt(tanhBounds.high, MPFR_RNDN);
            if (low == high) {
                const double anchor = mpfr_get_d(tanhBounds.high, MPFR_RNDU);
                return {anchor, {0, 0x1p-51}, std::bit_cast<Word>(low)};
            }
        }
    }

    bool exceeds(Sample sample, Bounds error) {
        if (error.low > limit) return true;
        if (error.high <= limit) return false;

        // In the saturated region tanh(x) is strictly below 1.
        const double result = number(sample.oriented());
        if (number(sample.magnitude()) >= 16) {
            if (result == 1 + limit) return true;
            if (result == 1 - limit) return false;
        }
        for (mpfr_prec_t bits = 384; bits <= 1536; bits *= 2) {
            exactError(sample, errorA, bits);
            if (mpfr_cmp_d(errorA.low, limit) > 0) return true;
            if (mpfr_cmp_d(errorA.high, limit) <= 0) return false;
        }
        std::fputs("unresolved relative threshold comparison\n", stderr);
        std::abort();
    }

    int compare(Sample a, Sample b) {
        const double r = number(a.oriented());
        const double s = number(b.oriented());
        if (r == s) {
            if (r == 0 || std::isinf(r) || a.magnitude() == b.magnitude()) return 0;
            if (number(std::min(a.magnitude(), b.magnitude())) >= 16) {
                const int order = a.magnitude() < b.magnitude() ? -1 : 1;
                return r > 0 && r < 1 ? order : -order;
            }
        }
        if (std::isinf(r) && std::isinf(s)) return 0;

        for (mpfr_prec_t bits = 384; bits <= 1536; bits *= 2) {
            exactError(a, errorA, bits);
            exactError(b, errorB, bits);
            if (mpfr_cmp(errorA.low, errorB.high) > 0) return 1;
            if (mpfr_cmp(errorA.high, errorB.low) < 0) return -1;
            if (mpfr_equal_p(errorA.low, errorA.high) &&
                mpfr_equal_p(errorB.low, errorB.high) &&
                mpfr_equal_p(errorA.low, errorB.low)) return 0;
        }
        std::fputs("unresolved maximum comparison\n", stderr);
        std::abort();
    }

    void printError(Sample sample) {
        exactError(sample, errorA, 384);
        const long double lower = mpfr_get_ld(errorA.low, MPFR_RNDD);
        const long double upper = mpfr_get_ld(errorA.high, MPFR_RNDU);
        const long double value = (lower + upper) / 2;
        std::printf("relative_error=%.18Le power_of_two=2^(%.15Lf) "
                    "error_interval=[%.18Le,%.18Le] ",
                    value, std::log2(value), lower, upper);
    }
};

static Bounds errorBounds(double result, const Reference& reference) {
    if (result == 0) return {1, 1};
    if (std::isinf(result)) return {INFINITY, INFINITY};

    const double offset = (result - reference.anchor) / reference.anchor;
    const double lo = offset + reference.delta.low;
    const double hi = offset + reference.delta.high;
    // Cover binary64 error in offset, endpoint addition, and division.
    const double slack = 0x1p-48 * (std::abs(offset) + reference.delta.high);
    const double numeratorLow = std::max(0.0, std::max(lo, -hi) - slack);
    const double numeratorHigh = std::max(std::abs(lo), std::abs(hi)) + slack;
    return {numeratorLow / (1 - reference.delta.low) * (1 - 0x1p-51),
            numeratorHigh / (1 - reference.delta.high) * (1 + 0x1p-51)};
}

static int64_t rank(Word word) {
    const int64_t magnitude = word & magnitudeMask;
    return word & sign ? -magnitude : magnitude;
}

static uint64_t steps(Word from, Word to) {
    return std::abs(rank(from) - rank(to));
}

struct Measurement {
    Sample sample{};
    Word rounded = 0;
    Bounds error{};
    uint64_t distance = 0;
};

struct PeakError {
    Measurement best{};

    void consider(const Measurement& row, Oracle& oracle) {
        if (best.sample.magnitude() == 0 || row.error.low > best.error.high) {
            best = row;
        } else if (row.error.high >= best.error.low) {
            const int order = oracle.compare(row.sample, best.sample);
            if (order > 0 || (order == 0 && row.sample.input < best.sample.input))
                best = row;
        }
    }
};

struct Stats {
    uint64_t seen = 0;
    uint64_t nan = 0;
    uint64_t inf = 0;
    uint64_t over = 0;
    uint64_t different = 0;
    uint64_t moreThanOne = 0;
    uint64_t subnormalOutput = 0;
    uint64_t sameBits = 0;
    uint64_t zero = 0;
    uint64_t negativeZero = 0;
    uint64_t smallestViolatingDistance = UINT64_MAX;
    uint64_t largestViolatingDistance = 0;
    Measurement furthest{};
    PeakError worst{};

    void add(Sample sample, const Reference& reference, Oracle& oracle) {
        ++seen;
        const Word magnitude = sample.output & magnitudeMask;
        sameBits += sample.input == sample.output;
        zero += magnitude == 0;
        negativeZero += sample.output == sign;
        subnormalOutput += magnitude > 0 && magnitude < minNormal;
        if (magnitude > infinity) {
            ++nan;
            return;
        }
        inf += magnitude == infinity;
        const Word rounded = reference.rounded | (sample.input & sign);
        const Bounds error = errorBounds(number(sample.oriented()), reference);
        const uint64_t distance = steps(sample.output, rounded);
        const Measurement row{sample, rounded, error, distance};
        if (oracle.exceeds(sample, error)) {
            ++over;
            smallestViolatingDistance = std::min(smallestViolatingDistance, distance);
            largestViolatingDistance = std::max(largestViolatingDistance, distance);
        }
        different += distance != 0;
        moreThanOne += distance > 1;
        if (furthest.sample.magnitude() == 0 || distance > furthest.distance ||
            (distance == furthest.distance && sample.input < furthest.sample.input))
            furthest = row;
        worst.consider(row, oracle);
    }

    void merge(const Stats& source, Oracle& oracle) {
        seen += source.seen;
        nan += source.nan;
        inf += source.inf;
        over += source.over;
        different += source.different;
        moreThanOne += source.moreThanOne;
        subnormalOutput += source.subnormalOutput;
        sameBits += source.sameBits;
        zero += source.zero;
        negativeZero += source.negativeZero;
        smallestViolatingDistance = std::min(smallestViolatingDistance, source.smallestViolatingDistance);
        largestViolatingDistance = std::max(largestViolatingDistance, source.largestViolatingDistance);
        if (source.furthest.sample.magnitude() != 0 &&
            (furthest.sample.magnitude() == 0 || source.furthest.distance > furthest.distance ||
             (source.furthest.distance == furthest.distance &&
              source.furthest.sample.input < furthest.sample.input)))
            furthest = source.furthest;
        if (source.worst.best.sample.magnitude() != 0) worst.consider(source.worst.best, oracle);
    }
};

static void printSample(const Measurement& row) {
    std::printf("input=0x%08" PRIx32 " result=0x%08" PRIx32 " reference=0x%08" PRIx32
                " steps=%" PRIu64 "\n",
                row.sample.input, row.sample.output, row.rounded, row.distance);
}

static void printStats(const char* group, const Stats& stats, Oracle& oracle) {
    std::printf("%s inputs=%" PRIu64 " above_2^-11=%" PRIu64 " nan_results=%" PRIu64
                " infinite_results=%" PRIu64 " nonzero_steps=%" PRIu64
                " above_one_step=%" PRIu64 "\n",
                group, stats.seen, stats.over, stats.nan, stats.inf, stats.different,
                stats.moreThanOne);
    if (stats.over)
        std::printf("steps_among_bound_violations=[%" PRIu64 ",%" PRIu64 "]\n",
                    stats.smallestViolatingDistance, stats.largestViolatingDistance);
    if (stats.worst.best.sample.magnitude() != 0) {
        std::printf("max_relative ");
        oracle.printError(stats.worst.best.sample);
        printSample(stats.worst.best);
        std::printf("max_steps ");
        oracle.printError(stats.furthest.sample);
        printSample(stats.furthest);
    }
}

static void nanGroup(const Word* image, Word first, uint64_t end) {
    std::map<Word, uint64_t> outputs;
    uint64_t nan = 0, same = 0, quieted = 0;
    for (uint64_t x = first; x < end; ++x) {
        const Word result = image[x];
        nan += (result & magnitudeMask) > infinity;
        same += result == x;
        quieted += result == (x | 0x00400000);
        ++outputs[result];
    }
    std::printf("nan_inputs=[0x%08" PRIx32 ",0x%08" PRIx64 "] inputs=%" PRIu64
                " nan_results=%" PRIu64 " same_bits=%" PRIu64 " with_quiet_bit_set=%" PRIu64
                " distinct_results=%zu\n", first, end - 1, end - first, nan, same, quieted,
                outputs.size());
    if (outputs.size() <= 16) {
        for (const auto& [result, count] : outputs)
            std::printf("  result=0x%08" PRIx32 " count=%" PRIu64 "\n", result, count);
    } else {
        std::printf("  output_word_range=[0x%08" PRIx32 ",0x%08" PRIx32 "] "
                    "full_mapping_in_capture\n",
                    outputs.begin()->first, outputs.rbegin()->first);
    }
}

static void summarize(const Word* image) {
    struct Partial {
        Stats normal;
        Stats subnormal;
    };
    std::vector<Partial> parts(omp_get_max_threads());
    #pragma omp parallel
    {
        Oracle oracle;
        Partial& partial = parts[omp_get_thread_num()];
        #pragma omp for schedule(static, 65536)
        for (Word x = 1; x < infinity; ++x) {
            const Reference reference = oracle.reference(x);
            Stats& stats = x < minNormal ? partial.subnormal : partial.normal;
            stats.add({x, image[x]}, reference, oracle);
            stats.add({x | sign, image[x | sign]}, reference, oracle);
        }
    }
    Oracle oracle;
    Stats finite, subnormal;
    for (const Partial& part : parts) {
        finite.merge(part.normal, oracle);
        subnormal.merge(part.subnormal, oracle);
    }
    finite.merge(subnormal, oracle);
    if (finite.seen != 2ull * (infinity - 1) || subnormal.seen != 2ull * (minNormal - 1))
        throw std::runtime_error("finite input count mismatch");

    printStats("finite_nonzero", finite, oracle);
    printStats("subnormal", subnormal, oracle);
    std::printf("subnormal result_subnormal=%" PRIu64 " input_bits_unchanged=%" PRIu64
                " result_positive_zero=%" PRIu64 " result_negative_zero=%" PRIu64 "\n",
                subnormal.subnormalOutput, subnormal.sameBits, subnormal.zero - subnormal.negativeZero,
                subnormal.negativeZero);
    for (Word x : {Word{0}, sign, infinity, infinity | sign})
        std::printf("corner input=0x%08" PRIx32 " result=0x%08" PRIx32 "\n", x, image[x]);
    for (Word inputSign : {Word{0}, sign}) {
        nanGroup(image, inputSign + infinity + 1, inputSign + 0x7fc00000);
        nanGroup(image, inputSign + 0x7fc00000, uint64_t{inputSign} + magnitudeMask + 1);
    }
}

static uint64_t differences(const Word* first, const Word* second, uint64_t size,
                            uint64_t& firstChanged) {
    uint64_t count = 0;
    uint64_t earliest = size;
    #pragma omp parallel for reduction(+:count) reduction(min:earliest) if(size > 65536)
    for (uint64_t i = 0; i < size; ++i) {
        if (first[i] != second[i]) {
            ++count;
            earliest = std::min(earliest, i);
        }
    }
    firstChanged = earliest;
    return count;
}

static void require(bool condition, const char* test) {
    if (!condition) throw std::runtime_error(test);
}

static void selfTest() {
    Oracle oracle;
    Stats stats;
    const Reference tiny = oracle.reference(1);
    stats.add({1, 1}, tiny, oracle);
    stats.add({1 | sign, sign}, tiny, oracle);
    stats.add({1, infinity}, tiny, oracle);
    stats.add({1, 0x7fc00000}, tiny, oracle);
    require(stats.seen == 4 && stats.over == 2 && stats.nan == 1 && stats.inf == 1,
            "synthetic bound and nonfinite counts");
    require(stats.sameBits == 1 && stats.subnormalOutput == 1 &&
            stats.zero == 1 && stats.negativeZero == 1, "synthetic subnormal counts");
    require(stats.worst.best.sample.output == infinity && stats.furthest.distance == infinity - 1,
            "synthetic maxima");
    require(steps(sign | 1, 1) == 2 && steps(sign, 0) == 0, "steps across signed zero");
    for (float r : {1 - float(limit), 1 + float(limit)}) {
        const Sample sample{infinity - 1, std::bit_cast<Word>(r)};
        require(oracle.exceeds(sample, errorBounds(r, oracle.reference(sample.magnitude()))) ==
                (r > 1), "saturated threshold");
    }

    const Word a[]{0, 1, 2, 3, 0x7fffffff};
    const Word b[]{0, 1, 7, 3, 0x7fc00000};
    uint64_t earliest = 0;
    require(differences(a, b, 5, earliest) == 2 && earliest == 2, "bitwise repeat detector");

    // A direct 512-bit MPFR calculation checks the rounded value and the
    // fast error interval independently of the anchor/delta calculation.
    mpfr_t x, t, e;
    mpfr_inits2(512, x, t, e, static_cast<mpfr_ptr>(nullptr));
    std::vector<Word> probes{
        1, minNormal - 1, minNormal, 0x397fffff, 0x39800000, 0x39800001,
        0x3f800000, 0x417fffff, 0x41800000, 0x41800001, infinity - 1};
    Word seed = 193;
    for (unsigned i = 0; i < 32768; ++i) {
        seed = seed * 1664525u + 1013904223u;
        probes.push_back(1 + ((seed & magnitudeMask) % (infinity - 1)));
    }
    uint64_t comparisons = 0;
    for (Word input : probes) {
        const Reference reference = oracle.reference(input);
        mpfr_set_d(x, number(input), MPFR_RNDN);
        mpfr_tanh(t, x, MPFR_RNDN);
        const Word rounded = std::bit_cast<Word>(mpfr_get_flt(t, MPFR_RNDN));
        require(reference.rounded == rounded, "rounded reference");
        for (Word output : {rounded, rounded - 1, rounded + 1, rounded ^ sign, Word{0}}) {
            mpfr_set_d(x, number(output), MPFR_RNDN);
            mpfr_sub(e, x, t, MPFR_RNDN);
            mpfr_abs(e, e, MPFR_RNDN);
            mpfr_div(e, e, t, MPFR_RNDN);
            const Bounds bounds = errorBounds(number(output), reference);
            require(mpfr_cmp_d(e, bounds.low) >= 0 && mpfr_cmp_d(e, bounds.high) <= 0,
                    "reference error enclosure");
            require(oracle.exceeds({input, output}, bounds) == (mpfr_cmp_d(e, limit) > 0),
                    "threshold against direct reference");
            ++comparisons;
        }
    }
    mpfr_clears(x, t, e, static_cast<mpfr_ptr>(nullptr));
    std::printf("host self-test: %zu reference inputs, %" PRIu64
                " error enclosures and threshold checks; corner, step, maximum and repeat controls passed\n",
                probes.size(), comparisons);
}

int main(int argc, char** argv) {
    try {
        if (argc == 2 && std::strcmp(argv[1], "--self-test") == 0) {
            selfTest();
            return EXIT_SUCCESS;
        }
        if (argc != 3) throw std::runtime_error("usage: analyze FIRST.u32le REPEAT.u32le");
        const Image first(argv[1]);
        const Image repeat(argv[2]);
        uint64_t firstChanged = 0;
        const uint64_t changed = differences(first.data, repeat.data, words, firstChanged);
        std::printf("repeat_words=%" PRIu64 " bitwise_differences=%" PRIu64 "\n", words, changed);
        if (changed)
            std::printf("first_difference=0x%08" PRIx64 " first=0x%08" PRIx32
                        " repeat=0x%08" PRIx32 "\n",
                        firstChanged, first.data[firstChanged], repeat.data[firstChanged]);
        std::puts("pass=1");
        summarize(first.data);
        if (changed) {
            std::puts("pass=2");
            summarize(repeat.data);
        }
    } catch (const std::exception& error) {
        std::fprintf(stderr, "%s\n", error.what());
        return EXIT_FAILURE;
    }
}
