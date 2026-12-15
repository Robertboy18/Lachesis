// HWFOLD1 fold-d69 harness. Read README.md first.
// usage: harness probe.(ptx|cubin) jit.cubin pattern seconds trials line queue
//   pattern 1 (A): one CTA on every SM, W on SM s < S/2 and R on SM s + S/2; every line reset to OLD before each launch.
//   pattern 2 (B): one CTA on every SM; before each launch the map slots are reset to old map PAR (PAR alternating).
//   Launches until `seconds` have passed. line and queue must equal the probe's LINE and QUEUE (go.sh passes both).
#include "driver.hpp"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <iomanip>
#include <map>

namespace {
constexpr std::uint32_t kOld = 0xa5a5a5a5u;
constexpr std::uint32_t kUnset = 0xffffffffu;
constexpr int kCounters = 4096;  // one role counter per %smid
constexpr unsigned kCtl = 1024;  // the probe's control words lie below this shared offset
constexpr std::uint32_t kTile[4]{0xa0a0a0a0u, 0xb0b0b0b0u, 0xa1a1a1a1u, 0xb1b1b1b1u};  // old 0, new 0, old 1, new 1

int log2bin(std::uint32_t v) { return v ? 31 - __builtin_clz(v) : 0; }

struct Bins {
    std::array<std::uint64_t, 32> trials{}, fired{};
    void add(std::uint32_t v, bool isFired) {
        ++trials[log2bin(v)];
        if (isFired) ++fired[log2bin(v)];
    }
    void print(const char* name, const char* what) const {
        for (int b = 0; b < 32; ++b) {
            if (!trials[b]) continue;
            std::cout << name << " [" << (b ? 1ull << b : 0) << "," << (2ull << b) << ") trials=" << trials[b] << ' '
                      << what << '=' << fired[b] << '\n';
        }
    }
};

CUtensorMap encode(CUdeviceptr tile) {
    // one dimension of 32 words, one 32-word box: the map's only varying field is the tile's address
    CUtensorMap desc{};
    const cuuint64_t extent[]{32}, pitch[]{128};
    const cuuint32_t box[]{32}, strides[]{1};
    CUDA(cuTensorMapEncodeTiled(&desc, CU_TENSOR_MAP_DATA_TYPE_UINT32, 1, reinterpret_cast<void*>(tile), extent, pitch,
                                box, strides, CU_TENSOR_MAP_INTERLEAVE_NONE, CU_TENSOR_MAP_SWIZZLE_NONE,
                                CU_TENSOR_MAP_L2_PROMOTION_NONE, CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE));
    return desc;
}
}  // namespace

int main(int argc, char** argv) {
    if (argc != 8) {
        std::cerr << "usage: harness probe.(ptx|cubin) jit.cubin pattern seconds trials line queue\n";
        return 2;
    }
    const int pattern = std::stoi(argv[3]);
    const double seconds = std::stod(argv[4]);
    const unsigned trials = std::stoul(argv[5]), line = std::stoul(argv[6]), queue = std::stoul(argv[7]);
    if ((pattern != 1 && pattern != 2) || seconds <= 0 || trials < 1 || trials > 65536 || line < 16 || line % 16 ||
        line > 16384 || queue % 16) {
        return 2;
    }

    const Device gpu;
    if (gpu.sms > kCounters) return 2;
    const unsigned half = gpu.sms / 2;
    const unsigned units = pattern == 1 ? half : gpu.sms;  // pairs (A) or CTAs (B)
    const unsigned blocks = gpu.sms;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));

    // One CTA per SM: a footprint over half the SM, checked against the occupancy API and the CTA's shared bytes.
    int perSm{}, staticBytes{}, reserved{}, residents{};
    CUDA(cuDeviceGetAttribute(&perSm, CU_DEVICE_ATTRIBUTE_MAX_SHARED_MEMORY_PER_MULTIPROCESSOR, gpu.dev));
    const unsigned dynamicBytes = perSm / 2 + 1024;
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, dynamicBytes));
    CUDA(cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_PREFERRED_SHARED_MEMORY_CARVEOUT, 100));
    CUDA(cuFuncGetAttribute(&staticBytes, CU_FUNC_ATTRIBUTE_SHARED_SIZE_BYTES, probe));
    CUDA(cuDeviceGetAttribute(&reserved, CU_DEVICE_ATTRIBUTE_RESERVED_SHARED_MEMORY_PER_BLOCK, gpu.dev));
    CUDA(cuOccupancyMaxActiveBlocksPerMultiprocessor(&residents, probe, 256, dynamicBytes));
    const long footprint = (dynamicBytes + staticBytes + 127L) / 128 * 128 + reserved;
    const unsigned needed = kCtl + (pattern == 1 ? std::max(2 * line, queue) : 256);
    std::cout << "pattern=" << (pattern == 1 ? "A" : "B") << " blocks=" << blocks << (pattern == 1 ? " pairs=" : " ctas=")
              << units << " trials_per_unit=" << trials << " line=" << line << " queue=" << queue
              << " dynamic_shared_bytes=" << dynamicBytes << " cta_footprint=" << footprint
              << " shared_per_sm=" << perSm << " predicted_ctas_per_sm=" << residents << std::endl;
    if (residents != 1 || 2 * footprint <= perSm) {
        std::cerr << "residency is not one CTA per SM\n";
        return 2;
    }
    if (needed > dynamicBytes) {
        std::cerr << "line and queue need " << needed << " shared bytes\n";
        return 2;
    }

    const std::size_t slotBytes = pattern == 1 ? line : 128;
    const std::size_t lineBytes = std::size_t(units) * trials * slotBytes, recBytes = std::size_t(units) * trials * 16;
    const std::size_t ctlBytes = kCounters * 4 + std::size_t(units) * 256, hdrBytes = std::size_t(units) * 32;
    const std::size_t auxBytes = pattern == 1 ? std::max<std::size_t>(std::size_t(units) * queue, 16) : 65536;
    CUdeviceptr recs{}, hdr{}, lines{}, ctl{}, flood{}, aux{}, pristine[2]{};
    CUDA(cuMemAlloc(&recs, recBytes));
    CUDA(cuMemAlloc(&hdr, hdrBytes));
    CUDA(cuMemAlloc(&lines, lineBytes));
    CUDA(cuMemAlloc(&ctl, ctlBytes));
    CUDA(cuMemAlloc(&flood, std::size_t(units) * 65536));
    CUDA(cuMemAlloc(&aux, auxBytes));
    if (pattern == 2) {
        // aux: new map 0 at +0, new map 1 at +128; the four tiles 512 bytes apart from a 2048-aligned base, so old map
        // PAR and new map PAR differ in one address bit (checked below on the encoded bytes)
        const CUdeviceptr tiles = (aux + 4096 + 2047) / 2048 * 2048;
        for (int k = 0; k < 4; ++k) CUDA(cuMemsetD32(tiles + 512 * k, kTile[k], 128));
        std::array<CUtensorMap, 4> maps{};
        for (int k = 0; k < 4; ++k) maps[k] = encode(tiles + 512 * k);
        for (int p = 0; p < 2; ++p) {
            const auto* o = reinterpret_cast<const unsigned char*>(&maps[2 * p]);
            const auto* n = reinterpret_cast<const unsigned char*>(&maps[2 * p + 1]);
            int bits = 0, first = -1, last = -1;
            for (int b = 0; b < 128; ++b) {
                if (o[b] == n[b]) continue;
                bits += __builtin_popcount(o[b] ^ n[b]);
                if (first < 0) first = b;
                last = b;
            }
            std::cout << "map_diff par=" << p << " bits=" << bits << " bytes=[" << first << "," << last << "]\n";
            // a load reading the map while the overwrite lands sees old or new map: no torn 4-byte word can mix them
            if (bits == 0 || first / 4 != last / 4) {
                std::cerr << "old and new map " << p << " do not differ within one 4-byte word\n";
                return 2;
            }
            CUDA(cuMemcpyHtoD(aux + 128 * p, &maps[2 * p + 1], 128));
            std::vector<CUtensorMap> fill(std::size_t(units) * trials, maps[2 * p]);
            CUDA(cuMemAlloc(&pristine[p], lineBytes));
            CUDA(cuMemcpyHtoD(pristine[p], fill.data(), lineBytes));
        }
    }
    std::vector<std::array<std::uint32_t, 4>> rec(std::size_t(units) * trials);
    std::vector<std::array<std::uint32_t, 8>> head(units);

    std::uint64_t launches = 0, valid = 0, fired = 0, oldWords = 0, otherWords = 0, primeBad = 0, timeouts = 0,
                  missing = 0, absent = 0, moved = 0, movedTrials = 0, aborted = 0;
    std::uint64_t cls[4]{};  // B: old, new, prev, mixed
    Bins byWriter, byLag;
    std::vector<std::uint64_t> unitTrials(units), unitFired(units);
    std::vector<std::array<std::uint32_t, 2>> unitSm(units, {kUnset, kUnset});
    std::vector<char> unitMoved(units);
    std::map<std::uint32_t, std::uint64_t> oldCounts;  // A: stale trials by number of OLD words
    int shown = 0;
    unsigned par = 0;
    void* args[]{&recs, &hdr, &lines, &ctl, &flood, &aux, const_cast<unsigned*>(&half), &par};
    const auto start = std::chrono::steady_clock::now();
    double elapsed = 0, reported = 0;
    do {
        par = launches & 1;
        if (pattern == 1) {
            CUDA(cuMemsetD32Async(lines, kOld, lineBytes / 4, gpu.stream));
        } else {
            CUDA(cuMemcpyDtoDAsync(lines, pristine[par], lineBytes, gpu.stream));
        }
        CUDA(cuMemsetD8Async(ctl, 0, ctlBytes, gpu.stream));
        CUDA(cuMemsetD32Async(recs, kUnset, recBytes / 4, gpu.stream));
        CUDA(cuMemsetD32Async(hdr, kUnset, hdrBytes / 4, gpu.stream));
        CUDA(cuLaunchKernel(probe, blocks, 1, 1, 256, 1, 1, dynamicBytes, gpu.stream, args, nullptr));
        gpu.wait();
        CUDA(cuMemcpyDtoH(rec.data(), recs, recBytes));
        CUDA(cuMemcpyDtoH(head.data(), hdr, hdrBytes));
        // Roles come from %smid (A) or %ctaid (B); a CTA whose %smid changed during the launch (preemption) voids its
        // unit's trials for that launch.
        for (unsigned u = 0; u < units; ++u) {
            const auto& h = head[u];
            unitMoved[u] = 0;
            if (h[0] == kUnset || (pattern == 1 && h[3] == kUnset)) {
                ++absent;
                continue;
            }
            if (h[0] != h[1] || (pattern == 1 && h[3] != h[4])) {
                ++moved;
                unitMoved[u] = 1;
            }
            if (pattern == 1 && (h[6] || h[7])) ++aborted;
            unitSm[u] = {h[0], pattern == 1 ? h[3] : h[0]};
        }
        for (std::size_t i = 0; i < rec.size(); ++i) {
            const auto& r = rec[i];
            const unsigned u = i / trials;
            if (pattern == 1) {
                if (r[0] == kUnset || r[1] == kUnset || r[2] == kUnset) {
                    if (r[2] != kUnset && (r[2] & 0x80000000u)) {
                        ++timeouts;
                    } else {
                        ++missing;
                    }
                    continue;
                }
                if (unitMoved[u]) {
                    ++movedTrials;
                    continue;
                }
                const unsigned nOld = r[1] & 0xffff, nOther = r[1] >> 16, nPrime = r[2] & 0xffff;
                if (nPrime) {
                    ++primeBad;
                    continue;
                }
                const bool stale = nOld != 0;
                ++valid;
                ++unitTrials[u];
                oldWords += nOld;
                otherWords += nOther;
                if (stale) {
                    ++fired;
                    ++unitFired[u];
                    ++oldCounts[nOld];
                    if (shown < 16) {
                        ++shown;
                        std::cout << "stale launch=" << launches << " pair=" << u << " trial=" << i % trials
                                  << " w_sm=" << unitSm[u][0] << " r_sm=" << unitSm[u][1] << " old=" << nOld
                                  << " other=" << nOther << " w_cycles=" << r[0] << " r_lag=" << r[3] << std::endl;
                    }
                }
                byWriter.add(r[0], stale);
                byLag.add(r[3], stale);
            } else {
                if (r[0] == kUnset) {
                    ++missing;
                    continue;
                }
                if (unitMoved[u]) {
                    ++movedTrials;
                    continue;
                }
                const unsigned nOld = r[0] & 0xff, nNew = (r[0] >> 8) & 0xff, nPrev = (r[0] >> 16) & 0xff;
                const int k = nOld == 32 ? 0 : nNew == 32 ? 1 : nPrev == 32 ? 2 : 3;
                ++valid;
                ++cls[k];
                ++unitTrials[u];
                if (k == 1) {
                    ++fired;
                    ++unitFired[u];
                }
                if (k != 0 && shown < 16) {
                    ++shown;
                    std::cout << (k == 1 ? "new" : k == 2 ? "prev" : "mixed") << " launch=" << launches << " par=" << par
                              << " cta=" << u << " trial=" << i % trials << " sm=" << unitSm[u][0] << " old=" << nOld
                              << " new=" << nNew << " prev=" << nPrev << " load_cycles=" << r[1] << std::endl;
                }
                byLag.add(r[1], k == 1);
            }
        }
        ++launches;
        elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
        // running totals, flushed, so a row killed by its timeout or a launch error keeps what it counted
        if (elapsed - reported >= 10) {
            reported = elapsed;
            std::cout << "progress launches=" << launches << " valid=" << valid << (pattern == 1 ? " stale=" : " new=")
                      << fired << " missing=" << missing << " flag_timeouts=" << timeouts << std::endl;
        }
    } while (elapsed < seconds);

    std::cout << "launches=" << launches << " seconds=" << std::fixed << std::setprecision(1) << elapsed << '\n';
    if (pattern == 1) {
        std::cout << "valid=" << valid << " stale=" << fired << " old_words=" << oldWords
                  << " other_words=" << otherWords << " prime_not_old=" << primeBad << " flag_timeouts=" << timeouts
                  << " missing=" << missing << '\n'
                  << "pair_launches_absent=" << absent << " moved=" << moved << " moved_trials=" << movedTrials
                  << " aborted=" << aborted << '\n';
        for (const auto& [n, count] : oldCounts) std::cout << "stale_old_words=" << n << " trials=" << count << '\n';
        byWriter.print("w_cycles", "stale");
        byLag.print("r_lag", "stale");
    } else {
        std::cout << "valid=" << valid << " old=" << cls[0] << " new=" << cls[1] << " prev=" << cls[2]
                  << " mixed=" << cls[3] << " missing=" << missing << '\n'
                  << "cta_launches_absent=" << absent << " moved=" << moved << " moved_trials=" << movedTrials << '\n';
        byLag.print("load_cycles", "new");
    }
    for (unsigned u = 0; u < units; ++u) {
        if (unitFired[u]) {
            std::cout << (pattern == 1 ? "stale_pair=" : "new_cta=") << u << " sm=" << unitSm[u][0] << ','
                      << unitSm[u][1] << " trials=" << unitTrials[u] << " fired=" << unitFired[u] << '\n';
        }
    }
    for (CUdeviceptr p : pristine) {
        if (p) CUDA(cuMemFree(p));
    }
    CUDA(cuMemFree(aux));
    CUDA(cuMemFree(flood));
    CUDA(cuMemFree(ctl));
    CUDA(cuMemFree(lines));
    CUDA(cuMemFree(hdr));
    CUDA(cuMemFree(recs));
    CUDA(cuModuleUnload(module));
    return 0;
}
