#pragma once

#include <array>
#include <cstdint>
#include <cstring>
#include <optional>
#include <stdexcept>

constexpr unsigned M = 64, N = 64, K = 16, Cells = M * N;
using Word = std::uint32_t;
using Half = std::uint16_t;
using Tile = std::array<Word, Cells>;

// These integers are small enough to be exact in both input formats and in f32.
inline Word bits(float value) {
    Word word;
    static_assert(sizeof word == sizeof value);
    std::memcpy(&word, &value, sizeof word);
    return word;
}

struct Format {
    const char* name;
    Word idesc;
    Half exponent, quiet;
    bool bf16;

    Half small(int value) const {
        if (value == 0) return 0;
        const Word word = bits(static_cast<float>(value));
        if (bf16) return word >> 16;
        return ((word >> 16) & 0x8000) | (((word >> 23 & 0xff) - 112) << 10) | ((word >> 13) & 0x3ff);
    }

    Half special(unsigned i) const {
        if (i >= 8) return exponent | (i == 9 ? 0x8000 : 0);
        const auto payload = i % 2 == 0 ? 3 : 17;
        return exponent | (i & 2 ? quiet : 0) | (i & 4 ? 0x8000 : 0) | payload;
    }
};

inline constexpr Format Formats[] = {
    {"f16",  0x04100010, 0x7c00, 0x0200, false},
    {"bf16", 0x04100490, 0x7f80, 0x0040, true},
};

struct Input {
    std::array<Half, (M + N) * K> ab{};
    Tile c{};
    std::array<std::optional<Word>, Cells> expected{};
};

inline Input operands(Format fmt, bool use_d, bool calibration, bool alternate = false) {
    // B columns are stored consecutively after A rows.
    std::array<std::array<int, K>, M> a{};
    std::array<std::array<int, K>, N> b{};
    Input input;
    for (unsigned r = 0; r < M; ++r) {
        a[r].fill(1);
        a[r][0] = static_cast<int>(r + 1 + (r == 0 && alternate));
        a[r][8] = 2;
        if (!calibration && r % 16 == 0) a[r].fill(0);
        for (unsigned k = 0; k < K; ++k) input.ab[r * K + k] = fmt.small(a[r][k]);
    }
    for (unsigned j = 0; j < N; ++j) {
        b[j].fill(1);
        b[j][0] = 64;
        b[j][1] = static_cast<int>(j + 1);
        b[j][8] = -1;
        if (!calibration) {
            b[j][6] = b[j][14] = j % 2 == 0 ? 2 : -2;
            if (j % 16 == 0) b[j].fill(0);
        }
        for (unsigned k = 0; k < K; ++k) input.ab[(M + j) * K + k] = fmt.small(b[j][k]);
    }

    if (!calibration) {
        constexpr unsigned slots[] = {2, 3, 4, 5, 10, 11, 12, 13};
        for (unsigned i = 0; i < M; ++i) {
            const unsigned profile = i % 16;
            const unsigned quarter = i / 16;
            auto set = [&](unsigned offset) {
                Half* words = input.ab.data() + offset * K;
                if (profile >= 4 && profile < 14) {
                    const unsigned special = profile - 4;
                    words[slots[(special + quarter + (offset >= M ? 1 : 0)) % 8]] = fmt.special(special);
                }
                if (profile >= 14) {
                    words[slots[quarter]] = fmt.special(profile == 14 ? 8 : 9);
                    words[slots[quarter + 4]] = fmt.special(profile == 14 ? 9 : 8);
                }
            };
            set(i);
            set(M + i);
            if (fmt.bf16 && profile == 2) input.ab[i * K + 6] = 0x7f7f;  // max finite × ±2
            if (fmt.bf16 && profile == 3) {
                input.ab[i * K + 6] = input.ab[i * K + 14] = 0x7e80;  // 2 × (2^126 × ±2)
            }
        }
    }

    for (unsigned r = 0; r < M; ++r) {
        for (unsigned j = 0; j < N; ++j) {
            const unsigned i = r * N + j;
            int small_c = static_cast<int>((r + j) % 5) - 2;
            input.c[i] = bits(static_cast<float>(small_c));
            if (!calibration) {
                // Ten raw f32 cases with zero products in row 0, and again with nonzero products in row 1.
                const unsigned slot = j % 16;
                const unsigned profile = (j / 16) * 3 + slot;
                if (r == 0 && j < 2) {
                    small_c = static_cast<int>(j);
                    input.c[i] = bits(static_cast<float>(small_c));
                } else if (r % 16 < 2 && slot >= 1 && slot <= 3 && profile >= 3) {
                    const unsigned s = profile - 3;
                    const Word sign = (s < 8 ? s & 4 : s & 1) ? 0x80000000 : 0;
                    const Word payload = s < 8 ? ((s & 2 ? 0x00400000 : 0) | (s & 1 ? 0x12345 : 0x17)) : 0;
                    input.c[i] = sign | 0x7f800000 | payload;
                }
            }
            bool open = use_d && (input.c[i] & 0x7f800000) == 0x7f800000;
            for (unsigned k = 0; k < K; ++k) {
                open |= (input.ab[r * K + k] & fmt.exponent) == fmt.exponent;
                open |= (input.ab[(M + j) * K + k] & fmt.exponent) == fmt.exponent;
            }
            if (open) continue;

            if (!calibration && fmt.bf16 && (r % 16 == 2 || r % 16 == 3) && j % 16 != 0) {
                input.expected[i] = j % 2 == 0 ? 0x7f800000 : 0xff800000;
            } else {
                // These small integer products and C are exact within Numerics.blackwell's 25-bit window.
                int sum = use_d ? small_c : 0;
                for (unsigned k = 0; k < K; ++k) sum += a[r][k] * b[j][k];
                input.expected[i] = bits(static_cast<float>(sum));
            }
        }
    }
    return input;
}
