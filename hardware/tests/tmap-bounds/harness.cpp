// TMAP-BOUNDS harness: runs one row of README.md's table per process, since a fault ends the context.
//   harness --list                          rows, roles and each question row's control and calibration
//   harness probe.cubin <row|none> <driver|replace>
// Prints `info pid=<its process id>` first, for go.sh to find its Xid lines in the kernel log, then one `outcome=` line:
// complete with its check, fault:<CUDA error>, hang, noload:<error> or encode-rejected:<error>.
#include "driver.hpp"

#include <unistd.h>

#include <cstdint>
#include <cstdio>
#include <optional>
#include <sstream>

namespace {

// Edge: the first byte of a never-mapped page that follows a mapped one. Low: the first byte of a mapped page that
// follows a never-mapped one. Twin: a place mapped on both sides. Shared: the probe's shared allocation's generic address.
enum Anchor { Edge, Low, Twin, Shared };
enum Op : std::uint32_t { None = 0, Load = 1, Store = 2, Lds = 3 };

constexpr std::uint32_t kDyn = 4096, kStride = 128, kSharedBase = 1024, kCtaWindow = 1u << 24,
                         kB300Shared = 233472, kCanary = 0xa5a5a5a5u, kSource = 0x50000000u,
                         kDyn16 = kSharedBase + 256 * 16 * 4 + kSharedBase,
                         kDyn256 = kSharedBase + 256 * 256 * 4 + kSharedBase;
constexpr std::uint64_t kStride1K = 1024;

struct Row {
    std::string name, role;  // role: q (the question), ctl (should complete), cal (should fault)
    // A question row's control and calibration: its fault counts only if the control completes with check=ok and the
    // calibration faults with the same CUDA error.
    std::string ctl, cal;
    Op op;
    std::uint32_t rank;
    Anchor anchor;
    std::uint64_t back;  // the tensor's base is the anchor minus back
    std::uint32_t ext[2], box[2];
    std::int32_t c[2];
    std::int32_t soff;  // the box's shared offset; negative counts from the allocation's end
    std::uint64_t stride = kStride;
    std::uint32_t dyn = kDyn;
};

std::vector<Row> rows() {
    struct Shape {
        std::uint64_t back;
        std::uint32_t ext[2], box[2];
        std::int32_t c[2];
    };
    std::vector<Row> out;
    // A row of one op. A question row names its control's and calibration's variants (`ctl`, `cal`); other rows leave
    // them empty.
    auto add = [&](Op op, const std::string& name, const char* role, Anchor anchor, std::uint32_t rank, const Shape& s,
                   const std::string& ctl = "", const std::string& cal = "") {
        const std::string suffix = std::string(op == Load ? ".load" : ".store") + (rank == 1 ? ".1d" : ".2d");
        out.push_back({name + suffix, role, ctl.empty() ? "" : ctl + suffix, cal.empty() ? "" : cal + suffix, op, rank,
                       anchor, s.back, {s.ext[0], s.ext[1]}, {s.box[0], s.box[1]}, {s.c[0], s.c[1]}, 1024});
    };
    // Its load and its store.
    auto both = [&](const std::string& name, const char* role, Anchor anchor, std::uint32_t rank, const Shape& s,
                    const std::string& ctl = "", const std::string& cal = "") {
        for (Op op : {Load, Store}) add(op, name, role, anchor, rank, s, ctl, cal);
    };
    for (std::uint32_t rank : {1u, 2u}) {
        const bool one = rank == 1;
        // c1: a box wholly out of bounds (1D above the extent, 2D below the last row) at a base that is not global memory.
        Shape oob = one ? Shape{0, {64, 1}, {16, 1}, {64, 0}} : Shape{0, {32, 8}, {16, 4}, {0, 8}};
        Shape in = oob;
        in.c[0] = in.c[1] = 0;
        both("c1.unmapped", "q", Edge, rank, oob, "c1.mapped", "c1.unmapped-in");
        both("c1.shared", "q", Shared, rank, oob, "c1.mapped", "c1.shared-in");
        both("c1.mapped", "ctl", Twin, rank, oob);
        both("c1.unmapped-in", "cal", Edge, rank, in);
        both("c1.shared-in", "cal", Shared, rank, in);
        // c2: the tensor runs from mapped bytes into the never-mapped page; the box ends at the page's edge.
        Shape straddle = one ? Shape{256, {1024, 1}, {16, 1}, {48, 0}} : Shape{512, {32, 64}, {16, 4}, {16, 0}};
        Shape past = straddle;
        (one ? past.c[0] : past.c[1]) = one ? 64 : 4;
        both("c2.straddle", "q", Edge, rank, straddle, "c2.twin", "c2.past-edge");
        both("c2.twin", "ctl", Twin, rank, straddle);
        both("c2.past-edge", "cal", Edge, rank, past);
        // c3: the tensor ends at the page's edge; the box crosses its upper bound (1D; 2D in both dimensions).
        Shape cross = one ? Shape{256, {64, 1}, {16, 1}, {56, 0}} : Shape{1024, {32, 8}, {16, 4}, {24, 6}};
        Shape longer = cross;
        (one ? longer.ext[0] : longer.ext[1]) = one ? 72 : 10;
        both("c3.cross", "q", Edge, rank, cross, "c3.twin", "c3.extended");
        both("c3.twin", "ctl", Twin, rank, cross);
        both("c3.extended", "cal", Edge, rank, longer);
        if (!one) {  // dimension 0 alone: row 7's out-of-bounds samples would lie at the edge, rows 4-6's on mapped rows
            Shape crossX = cross;
            crossX.c[1] = 4;
            both("c3.cross-x", "q", Edge, rank, crossX, "c3.cross-x-twin", "c3.extended");
            both("c3.cross-x-twin", "ctl", Twin, rank, crossX);
        }
        // c3 at the lower bound: the tensor starts at a mapped page's first byte after a never-mapped page; the box
        // starts below it (1D x = -8; 2D at (-8, -2)). The calibration moves the base down so those samples are in bounds.
        Shape low = one ? Shape{0, {64, 1}, {16, 1}, {-8, 0}} : Shape{0, {32, 8}, {16, 4}, {-8, -2}};
        Shape lowIn = one ? Shape{32, {64, 1}, {16, 1}, {0, 0}} : Shape{256, {32, 10}, {16, 4}, {0, 0}};
        both("c3.low", "q", Low, rank, low, "c3.low-twin", "c3.low-in");
        both("c3.low-twin", "ctl", Twin, rank, low);
        both("c3.low-in", "cal", Low, rank, lowIn);
        // c4: which page a wholly out-of-bounds copy touches, its tensor's (its base's) or its box's. c1's tensor ends a
        // tensor's length below the anchor and the box starts at it (1D x = 128; 2D y = 16): in `low` the base and the
        // whole tensor lie on the never-mapped page and the box's addresses on the mapped one, in `edge` the reverse.
        Shape split = one ? Shape{512, {64, 1}, {16, 1}, {128, 0}} : Shape{2048, {32, 8}, {16, 4}, {0, 16}};
        Shape splitIn = split;  // the box at the origin: in bounds, on the base's page
        splitIn.c[0] = splitIn.c[1] = 0;
        Shape splitLonger = split;  // the extent extended over the box: in bounds, on the box's page
        (one ? splitLonger.ext[0] : splitLonger.ext[1]) = one ? 144 : 20;
        both("c4.gap", "q", Low, rank, split, "c4.twin", "c4.gap-in");
        both("c4.overrun", "q", Edge, rank, split, "c4.twin", "c4.overrun-in");
        both("c4.twin", "ctl", Twin, rank, split);
        both("c4.gap-in", "cal", Low, rank, splitIn);
        both("c4.overrun-in", "cal", Edge, rank, splitLonger);
        // c5: which of its tensor's places a wholly out-of-bounds load touches: its base, its clamped element (the
        // box's origin clamped into the tensor: 1D x = 63; 2D (0, 7)) or its end (its last element and the byte past
        // it), all on one page in c4.gap. c1's tensor and box, the base half a tensor's length below the anchor (1D 128
        // bytes; 2D 4 rows): in `edge` (far) the base and the lower half lie on the mapped page and the upper half, the
        // end and the box on the never-mapped one; in `low` (near) the reverse. `below` is far with the box wholly
        // below the tensor (1D x = -16; 2D y = -4), so its clamped element is the base, mapped, and its end is not.
        // Loads alone: a store needs this split only if c4.gap's store faults.
        Shape halves = oob;
        halves.back = one ? 128 : 512;
        Shape halvesBelow = halves;  // the box wholly below the tensor: its clamped element is the base
        (one ? halvesBelow.c[0] : halvesBelow.c[1]) = one ? -16 : -4;
        Shape halvesEnd = halves;  // the box at the tensor's end: in bounds, the clamped element among its samples
        (one ? halvesEnd.c[0] : halvesEnd.c[1]) = one ? 48 : 4;
        Shape halvesIn = halves;  // the box at the origin: in bounds, at the base
        halvesIn.c[0] = halvesIn.c[1] = 0;
        add(Load, "c5.far", "q", Edge, rank, halves, "c5.twin", "c5.far-in");
        add(Load, "c5.near", "q", Low, rank, halves, "c5.twin", "c5.near-in");
        add(Load, "c5.twin", "ctl", Twin, rank, halves);
        add(Load, "c5.below", "q", Edge, rank, halvesBelow, "c5.below-twin", "c5.far-in");
        add(Load, "c5.below-twin", "ctl", Twin, rank, halvesBelow);
        add(Load, "c5.far-in", "cal", Edge, rank, halvesEnd);
        add(Load, "c5.near-in", "cal", Low, rank, halvesIn);
    }
    // q2: a 1D tile store whose out-of-bounds samples' shared bytes lie past the allocation's end.
    auto q2 = [&](const char* name, const char* role, Op op, std::uint32_t ext, std::uint32_t box, std::int32_t soff,
                  const char* ctl = "", const char* cal = "") {
        out.push_back({name, role, ctl, cal, op, 1, Twin, 4096, {ext, 1}, {box, 1}, {0, 0}, soff});
    };
    // as asked: source at the last 16 bytes
    q2("q2.lit.store", "q", Store, 4, 8, -16, "q2.lit-inside.store", "q2.lit-in.store");
    q2("q2.lit-inside.store", "ctl", Store, 4, 8, -144);  // the same alignment, the box inside
    q2("q2.lit-in.store", "cal", Store, 8, 8, -16);       // in-bounds samples past the end
    // the 128-byte-aligned twin (T533)
    q2("q2.al.store", "q", Store, 32, 64, -128, "q2.al-inside.store", "q2.al-in.store");
    q2("q2.al-inside.store", "ctl", Store, 32, 64, -256);
    q2("q2.al-in.store", "cal", Store, 64, 64, -128);
    // aligned, 16 bytes past the end as asked
    q2("q2.al16.store", "q", Store, 32, 36, -128, "q2.al16-inside.store", "q2.al16-in.store");
    q2("q2.al16-inside.store", "ctl", Store, 32, 36, -256);
    q2("q2.al16-in.store", "cal", Store, 36, 36, -128);
    q2("q2.al.load", "cal", Load, 32, 64, -128);  // zero fill past the end
    q2("q2.end.lds", "cal", Lds, 16, 16, 1024);   // a plain ld.shared at the end
    struct C6Shape {
        std::uint32_t ext[2], box[2];
        std::int32_t c[2], soff;
    };
    auto c6 = [&](const std::string& name, const char* role, std::uint32_t rank, const C6Shape& s,
                  const std::string& ctl = "") {
        const std::string suffix = ".store" + std::string(rank == 1 ? ".1d" : ".2d");
        out.push_back({name + suffix, role, ctl.empty() ? "" : ctl + suffix, "", Store, rank, Twin, 0,
                       {s.ext[0], s.ext[1]}, {s.box[0], s.box[1]}, {s.c[0], s.c[1]}, s.soff});
    };
    const std::int32_t c6Alloc = 64 * 1024 - kSharedBase - 128;
    const std::int32_t c6Cta = kCtaWindow - kSharedBase - 128;
    const std::int32_t c6Sm = kB300Shared - kSharedBase - 128;
    const C6Shape oneIn{{64, 1}, {64, 1}, {0, 0}, 1024};
    const C6Shape twoIn{{32, 2}, {32, 2}, {0, 0}, 1024};
    struct C6Case {
        const char* name;
        std::int32_t soff;
    };
    for (const C6Case& c : {C6Case{"alloc", c6Alloc}, C6Case{"cta-window", c6Cta}, C6Case{"sm-memory", c6Sm}}) {
        const std::string prefix = std::string("c6.") + c.name;
        c6(prefix, "q", 1, {{32, 1}, {64, 1}, {0, 0}, c.soff}, prefix + "-in");
        c6(prefix + "-in", "ctl", 1, oneIn);
        c6(prefix, "q", 2, {{32, 1}, {32, 2}, {0, 0}, c.soff}, prefix + "-in");
        c6(prefix + "-in", "ctl", 2, twoIn);
    }
    // c7: a 2D u32 store on a one-row 1 KiB tensor whose box's row 0 lies at the allocation's end minus 1,024 and
    // whose out-of-bounds rows run 255 KiB (256 x 256) or 15 KiB (256 x 16) past the allocation's end.
    auto c7 = [&](const char* name, const char* role, std::uint32_t ext1, std::uint32_t box1, std::int32_t soff,
                  std::uint32_t dyn, const char* ctl = "", const char* cal = "") {
        out.push_back({name, role, ctl, cal, Store, 2, Twin, 0, {256, ext1}, {256, box1}, {0, 0}, soff, kStride1K, dyn});
    };
    c7("c7.256x256.store.2d", "q", 1, 256, -1024, kDyn, "c7.256x256-inside.store.2d", "c7.in.store.2d");
    c7("c7.256x256-inside.store.2d", "ctl", 256, 256, 1024, kDyn256);
    c7("c7.256x16.store.2d", "q", 1, 16, -1024, kDyn, "c7.256x16-inside.store.2d", "c7.in.store.2d");
    c7("c7.256x16-inside.store.2d", "ctl", 16, 16, 1024, kDyn16);
    c7("c7.in.store.2d", "cal", 16, 16, -1024, kDyn);
    return out;
}

std::string errorName(CUresult rc) {
    const char* name = nullptr;
    cuGetErrorName(rc, &name);
    return name ? name : "CUDA_ERROR_" + std::to_string(rc);
}

[[noreturn]] void finish(const std::string& line, int code) {
    std::cout << line << std::endl;
    std::_Exit(code);
}

struct Params {
    CUdeviceptr out, map;
    std::uint64_t base, stride;
    std::uint32_t op, build, rank, ext0, ext1, box0, box1, c0, c1, soff, dyn;
};

// "complete", "fault:<error>", "launch-error:<error>", or "hang" after WATCHDOG_S seconds (default 4).
std::string launch(const Device& gpu, CUfunction probe, Params p) {
    if (p.dyn > kDyn) {
        if (CUresult rc = cuFuncSetAttribute(probe, CU_FUNC_ATTRIBUTE_MAX_DYNAMIC_SHARED_SIZE_BYTES, p.dyn);
            rc != CUDA_SUCCESS)
            return "launch-error:" + errorName(rc);
    }
    void* args[]{&p.out, &p.map, &p.base, &p.stride, &p.op, &p.build, &p.rank, &p.ext0,
                 &p.ext1, &p.box0, &p.box1, &p.c0, &p.c1, &p.soff, &p.dyn};
    CUresult rc = cuLaunchKernel(probe, 1, 1, 1, 32, 1, 1, p.dyn, gpu.stream, args, nullptr);
    if (rc != CUDA_SUCCESS) return "launch-error:" + errorName(rc);
    CUDA(cuEventRecord(gpu.done, gpu.stream));
    const char* limit = std::getenv("WATCHDOG_S");
    const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(limit ? std::atoi(limit) : 4);
    while ((rc = cuEventQuery(gpu.done)) == CUDA_ERROR_NOT_READY) {
        if (std::chrono::steady_clock::now() >= deadline) return "hang";
        std::this_thread::sleep_for(std::chrono::microseconds(100));
    }
    return rc == CUDA_SUCCESS ? "complete" : "fault:" + errorName(rc);
}

std::string hex(std::uint64_t v) {
    std::ostringstream s;
    s << "0x" << std::hex << v;
    return s.str();
}

}  // namespace

int main(int argc, char** argv) {
    if (argc == 2 && std::string(argv[1]) == "--list") {
        for (const Row& r : rows()) {
            std::cout << r.name << ' ' << r.role << (r.role == "q" ? " " + r.ctl + " " + r.cal : "") << '\n';
        }
        return 0;
    }
    const std::string kind = argc == 4 ? argv[3] : "";
    if (kind != "driver" && kind != "replace") {
        std::cerr << "usage: harness --list | harness probe.cubin <row|none> <driver|replace>\n";
        return 2;
    }
    Row row{"none", "", "", "", None, 1, Twin, 0, {16, 1}, {16, 1}, {0, 0}, 1024};
    if (std::string(argv[2]) != "none") {
        bool found = false;
        for (const Row& r : rows()) {
            if (r.name == argv[2]) row = r, found = true;
        }
        if (!found) {
            std::cerr << "unknown row " << argv[2] << '\n';
            return 2;
        }
    }

    std::cout << "info pid=" << getpid() << '\n';
    const Device gpu;
    CUmodule module{};
    if (CUresult rc = cuModuleLoad(&module, argv[1]); rc != CUDA_SUCCESS) finish("outcome=noload:" + errorName(rc), 4);
    CUfunction probe{};
    CUDA(cuModuleGetFunction(&probe, module, "probe"));

    // Three reservations of two granules each: `edge` has only its first granule mapped, `low` only its second, `twin` both.
    CUmemAllocationProp prop{};
    prop.type = CU_MEM_ALLOCATION_TYPE_PINNED;
    prop.location.type = CU_MEM_LOCATION_TYPE_DEVICE;
    prop.location.id = static_cast<int>(gpu.dev);
    std::size_t g{};
    CUDA(cuMemGetAllocationGranularity(&g, &prop, CU_MEM_ALLOC_GRANULARITY_MINIMUM));
    CUdeviceptr edgeR{}, lowR{}, twinR{};
    CUmemGenericAllocationHandle edgeH{}, lowH{}, twinH{};
    CUDA(cuMemAddressReserve(&edgeR, 2 * g, 0, 0, 0));
    CUDA(cuMemAddressReserve(&lowR, 2 * g, 0, 0, 0));
    CUDA(cuMemAddressReserve(&twinR, 2 * g, 0, 0, 0));
    CUDA(cuMemCreate(&edgeH, g, &prop, 0));
    CUDA(cuMemCreate(&lowH, g, &prop, 0));
    CUDA(cuMemCreate(&twinH, 2 * g, &prop, 0));
    CUDA(cuMemMap(edgeR, g, 0, edgeH, 0));
    CUDA(cuMemMap(lowR + g, g, 0, lowH, 0));
    CUDA(cuMemMap(twinR, 2 * g, 0, twinH, 0));
    CUmemAccessDesc access{};
    access.location = prop.location;
    access.flags = CU_MEM_ACCESS_FLAGS_PROT_READWRITE;
    CUDA(cuMemSetAccess(edgeR, g, &access, 1));
    CUDA(cuMemSetAccess(lowR + g, g, &access, 1));
    CUDA(cuMemSetAccess(twinR, 2 * g, &access, 1));
    // Every mapped word holds its region's tag plus its word offset.
    std::vector<std::uint32_t> edgeImage(g / 4), lowImage(g / 4), twinImage(2 * g / 4);
    for (std::size_t i = 0; i < edgeImage.size(); ++i) edgeImage[i] = 0x10000000u | static_cast<std::uint32_t>(i);
    for (std::size_t i = 0; i < lowImage.size(); ++i) lowImage[i] = 0x30000000u | static_cast<std::uint32_t>(i);
    for (std::size_t i = 0; i < twinImage.size(); ++i) twinImage[i] = 0x20000000u | static_cast<std::uint32_t>(i);
    CUDA(cuMemcpyHtoD(edgeR, edgeImage.data(), g));
    CUDA(cuMemcpyHtoD(lowR + g, lowImage.data(), g));
    CUDA(cuMemcpyHtoD(twinR, twinImage.data(), 2 * g));
    auto mapped = [&](std::uint64_t a) -> std::uint32_t* {
        if (a >= edgeR && a + 4 <= edgeR + g) return &edgeImage[(a - edgeR) / 4];
        if (a >= lowR + g && a + 4 <= lowR + 2 * g) return &lowImage[(a - lowR - g) / 4];
        if (a >= twinR && a + 4 <= twinR + 2 * g) return &twinImage[(a - twinR) / 4];
        return nullptr;
    };

    constexpr std::size_t outWords = 16 + kDyn256 / 4;
    CUdeviceptr out{}, map{};
    CUDA(cuMemAlloc(&out, outWords * 4));
    CUDA(cuMemAlloc(&map, 128));
    std::vector<std::uint32_t> res(outWords);
    auto run = [&](const Params& p, const char* label) {
        CUDA(cuMemsetD32(out, 0xffffffffu, outWords));
        // The host's writes (the images, the map's copy or zeroing, this reset) ran on the legacy default stream, which
        // the probe's stream now waits for (driver.hpp); finishing them here as well keeps this run's order explicit.
        CUDA(cuCtxSynchronize());
        const std::string outcome = launch(gpu, probe, p);
        if (outcome != "complete") finish(std::string("outcome=") + label + outcome, outcome == "hang" ? 124 : 3);
        CUDA(cuMemcpyDtoH(res.data(), out, outWords * 4));
    };

    // First launch: no copy; it reports the shared allocation's generic address.
    Params p{out, map, 0, kStride, None, 0, 1, 16, 1, 16, 1, 0, 0, 1024, kDyn};
    run(p, "first-launch-");
    const std::uint64_t shared = res[1] | std::uint64_t(res[2]) << 32;
    std::cout << "info granule=" << hex(g) << " edge=" << hex(edgeR + g) << " low=" << hex(lowR + g) << " twin=" << hex(twinR + g)
              << " shared=" << hex(shared) << " window=" << hex(res[9]) << " total_smem=" << res[3] << " dyn_smem=" << res[4]
              << " aggr_smem=" << res[8] << '\n';
    if (row.op == None) finish("outcome=complete check=ok", 0);

    const std::uint64_t anchor = row.anchor == Edge ? edgeR + g : row.anchor == Low ? lowR + g : row.anchor == Twin ? twinR + g : shared;
    const std::uint64_t base = anchor - row.back;
    const std::uint32_t soff = row.soff < 0 ? row.dyn + row.soff : row.soff;
    p = {out, map, base, row.stride, row.op, kind == "replace", row.rank, row.ext[0], row.ext[1], row.box[0], row.box[1],
         static_cast<std::uint32_t>(row.c[0]), static_cast<std::uint32_t>(row.c[1]), soff, row.dyn};
    std::cout << "info row=" << row.name << " map=" << kind << " base=" << hex(base) << " soff=" << soff << '\n';
    if (kind == "driver") {
        CUtensorMap tm{};
        const cuuint64_t dims[]{row.ext[0], row.ext[1]}, strides[]{row.stride};
        const cuuint32_t box[]{row.box[0], row.box[1]}, steps[]{1, 1};
        const CUresult rc = cuTensorMapEncodeTiled(&tm, CU_TENSOR_MAP_DATA_TYPE_UINT32, row.rank, reinterpret_cast<void*>(base),
                                                   dims, strides, box, steps, CU_TENSOR_MAP_INTERLEAVE_NONE,
                                                   CU_TENSOR_MAP_SWIZZLE_NONE, CU_TENSOR_MAP_L2_PROMOTION_NONE,
                                                   CU_TENSOR_MAP_FLOAT_OOB_FILL_NONE);
        if (rc != CUDA_SUCCESS) finish("outcome=encode-rejected:" + errorName(rc), 5);
        CUDA(cuMemcpyHtoD(map, &tm, sizeof tm));
    } else {
        CUDA(cuMemsetD8(map, 0, 128));
    }
    run(p, "");
    const std::uint64_t sharedNow = res[1] | std::uint64_t(res[2]) << 32;
    // The allocation's end is the declared one when the user and reserved shared bytes end right after the window.
    const bool endExact = res[8] == res[9] + row.dyn;
    if (row.op == Lds) finish("outcome=complete check=lds:" + hex(res[7]) + (endExact ? "" : ",end-not-exact") + " note=calibration-completed", 0);

    // Each box sample's source word (a store's shared pattern) and, if mapped, its global word.
    std::vector<std::string> bad;
    std::size_t checked = 0;
    auto expect = [&](const char* where, std::uint64_t at, std::uint32_t got, std::uint32_t want) {
        ++checked;
        if (got != want && bad.size() < 3) bad.push_back(std::string(where) + "+" + hex(at) + "=" + hex(got) + "!=" + hex(want));
        else if (got != want) bad.push_back("");
    };
    const std::uint32_t bytes = row.box[0] * row.box[1] * 4;
    auto sample = [&](std::uint32_t i, bool& inBounds) {
        const std::int64_t x = row.c[0] + std::int64_t(i % row.box[0]), y = row.c[1] + std::int64_t(i / row.box[0]);
        inBounds = x >= 0 && x < row.ext[0] && (row.rank == 1 || (y >= 0 && y < row.ext[1]));
        return base + std::uint64_t(y) * row.stride * (row.rank == 2) + std::uint64_t(x) * 4;
    };
    // Shared: a load's box holds each in-bounds sample's global word and zero elsewhere; a store's box keeps its
    // pattern; the guards keep the canary. An in-bounds sample at an address that is not mapped is not checked.
    std::vector<std::string> unmappedReads;  // what a load put in the box for in-bounds samples on unmapped memory
    const std::uint32_t rs = res[5], count = res[6];
    for (std::uint32_t k = 0; k < count && 16 + k < outWords; ++k) {
        const std::uint32_t s = rs + 4 * k;
        std::uint32_t want = kCanary;
        if (s >= soff && s < soff + bytes) {
            const std::uint32_t i = (s - soff) / 4;
            if (row.op == Store) {
                want = kSource | i;
            } else {
                bool inBounds;
                const std::uint64_t a = sample(i, inBounds);
                if (inBounds && !mapped(a)) {
                    if (unmappedReads.size() < 4) unmappedReads.push_back(hex(res[16 + k]));
                    continue;
                }
                want = inBounds ? *mapped(a) : 0;
            }
        }
        expect("shared", s, res[16 + k], want);
    }
    // Global, after a store: each in-bounds sample's word holds its shared word, and every other mapped word is unchanged.
    std::vector<std::uint64_t> unknown;
    std::string outside;
    if (row.op == Store) {
        std::vector<std::uint32_t> edgeNow(g / 4), lowNow(g / 4), twinNow(2 * g / 4);
        CUDA(cuMemcpyDtoH(edgeNow.data(), edgeR, g));
        CUDA(cuMemcpyDtoH(twinNow.data(), twinR, 2 * g));
        CUDA(cuMemcpyDtoH(lowNow.data(), lowR + g, g));
        const auto inTensor = [&](std::uint64_t a) {
            if (a < base) return false;
            const std::uint64_t rel = a - base;
            if (row.rank == 1) return rel < row.ext[0] * 4;
            const std::uint64_t y = rel / row.stride, x = rel % row.stride;
            return y < row.ext[1] && x < row.ext[0] * 4;
        };
        bool outsideChanged = false;
        const auto inspectOutside = [&](CUdeviceptr r, const std::vector<std::uint32_t>& current,
                                        const std::vector<std::uint32_t>& initial) {
            for (std::size_t w = 0; w < current.size(); ++w) {
                const std::uint64_t a = r + 4 * w;
                if (!inTensor(a) && current[w] != initial[w]) outsideChanged = true;
            }
        };
        inspectOutside(edgeR, edgeNow, edgeImage);
        inspectOutside(lowR + g, lowNow, lowImage);
        inspectOutside(twinR, twinNow, twinImage);
        if (row.name.rfind("c6.", 0) == 0) outside = outsideChanged ? " outside-tensor=changed" : " outside-tensor=unchanged";
        for (std::uint32_t i = 0; i < bytes / 4; ++i) {
            bool inBounds;
            const std::uint64_t a = sample(i, inBounds);
            if (!inBounds || !mapped(a)) continue;
            if (soff + 4 * i + 4 > row.dyn) unknown.push_back(a);  // its source lies past the allocation
            else *mapped(a) = kSource | i;
        }
        auto compare = [&](const char* where, CUdeviceptr r, const std::vector<std::uint32_t>& now, const std::vector<std::uint32_t>& image) {
            for (std::size_t w = 0; w < now.size(); ++w) {
                const std::uint64_t a = r + 4 * w;
                bool skip = false;
                for (std::uint64_t u : unknown) skip |= u == a;
                if (!skip) expect(where, a - r, now[w], image[w]);
            }
        };
        compare("edge", edgeR, edgeNow, edgeImage);
        compare("low", lowR + g, lowNow, lowImage);
        compare("twin", twinR, twinNow, twinImage);
    }
    std::string check = res[0] != 1 ? "not-done" : bad.empty() ? "ok" : "bad:" + std::to_string(bad.size());
    for (const std::string& b : bad) if (!b.empty()) check += "," + b;
    if (sharedNow != shared) check += ",shared-moved:" + hex(sharedNow);
    if (!endExact) check += ",end-not-exact:aggr=" + std::to_string(res[8]);
    // A calibration that completes cannot see the access its question row asks about.
    std::string note = row.role == "cal" ? " note=calibration-completed" : "";
    for (std::size_t i = 0; i < unmappedReads.size(); ++i) note += (i ? "," : " unmapped-reads=") + unmappedReads[i];
    finish("outcome=complete check=" + check + " words=" + std::to_string(checked) + note + outside, 0);
}
