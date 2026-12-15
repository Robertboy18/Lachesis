#!/usr/bin/env python3
"""Generate one PTX entry per placement and exposure, plus its launch manifest."""

import argparse
from dataclasses import dataclass
from pathlib import Path


PLACEMENTS = (
    ("unfenced", None),
    ("writer_before", "writer_before"),
    ("issuer_after", "issuer_after"),
    ("writer_after", "writer_after"),
    ("issuer_before", "issuer_before"),
    ("third_after", "third_after"),
)
FLOODS = ("quiet", "shared", "global")
HANDOFF_THREADS = 96
LANES = {"cross": (32, 0, 64), "adjacent": (0, 1, 2), "single": (0, 0, None)}
# 64 disjoint 16-byte slots per lane, with a stride of 256 lanes.
GLOBAL_BYTES = 64 * 16 * 256


@dataclass(frozen=True)
class Row:
    name: str
    geometry: str
    flood: str
    site: str = None
    delay: int = 0
    calibration: str = None
    timing: str = None
    comparison: tuple = ()


HEADER = """\
.version 8.8
.target sm_103a
.address_size 64

.shared .align 128 .b8 tile[16];
"""

COPY = """\
    @!%issuer bra COPY_DONE;
    cvta.param.u64 %map, descriptor;
    mov.u32 %x, 0;
    mov.u32 %src, tile;
    cp.async.bulk.tensor.2d.global.shared::cta.bulk_group [%map, {%x, %cta}], [%src];
    cp.async.bulk.commit_group;
    cp.async.bulk.wait_group 0;
COPY_DONE:
"""


def flood_code(flood):
    """Helpers warm up before announcing setup arrival, then continue independently."""
    if flood == "shared":
        address = f"""\
    and.b32 %lane, %thr, 31;
    shl.b32 %offset, %lane, 7;
    sub.u32 %warp, %thr, {HANDOFF_THREADS};
    shr.u32 %warp, %warp, 5;
    shl.b32 %warp, %warp, 12;
    add.u32 %offset, %offset, %warp;
    mov.u32 %shared, pressure;
    add.u32 %shared, %shared, %offset;
"""
        # Like R36, every instruction puts all 32 lanes of the warp in one bank.
        burst = "".join(
            f"    st.volatile.shared.u32 [%shared+{4 * i}], %thr;\n" for i in range(8)
        )
        advance = ""
    else:
        address = f"""\
    ld.param.u64 %global, [flood_base];
    cvta.to.global.u64 %global, %global;
    mad.wide.u32 %global, %cta, {GLOBAL_BYTES}, %global;
    mad.wide.u32 %global, %thr, 16, %global;
"""
        burst = "".join(
            f"    st.global.v4.u32 [%global+{4096 * i}], {{%thr, %thr, %thr, %thr}};\n"
            for i in range(8)
        )
        advance = "    add.u64 %global, %global, 32768;\n"
    return (
        "FLOOD:\n" + address + burst + advance
        + "    barrier.cta.arrive 1, 256;\n"
        + "    mov.u32 %iter, 7;\nFLOOD_LOOP:\n"
        + burst + advance
        + """\
    sub.u32 %iter, %iter, 1;
    setp.ne.u32 %more, %iter, 0;
    @%more bra FLOOD_LOOP;
    ret;
"""
    )


def clock_gate(label):
    # T987: consume an LDS result behind the deferred barrier before reading the clock.
    return f"""\
{label}:
    ld.volatile.shared.u32 %gate, [clock_gate];
    setp.eq.u32 %more, %gate, 0;
    @%more bra {label};
"""


def spin(cycles):
    return f"""\
SPIN_LOOP:
    mov.u64 %now, %clock64;
    sub.u64 %elapsed, %now, %start;
    setp.lt.u64 %more, %elapsed, {cycles};
    @%more bra SPIN_LOOP;
"""


def entry(row):
    name, geometry, flood = row.name, row.geometry, row.flood
    site, delay, calibration, timing = row.site, row.delay, row.calibration, row.timing
    same_lane = geometry == "single"
    same_warp = geometry == "adjacent"
    loaded = flood != "quiet"
    threads = 1 if same_lane else 2 if same_warp else HANDOFF_THREADS
    if site == "third_after" and same_warp:
        threads = 3
    if loaded:
        threads = 256

    writer, issuer, third = LANES[geometry]
    barrier = f"    barrier.cta.sync 0, {HANDOFF_THREADS};\n" if loaded else "    bar.sync 0;\n"
    gate_start = site == "issuer_after" and (timing or delay)
    role = site.split("_")[0] if site else None

    def step(at):
        if site != at:
            return ""
        if not (timing or delay):
            return f"    @%{role} fence.proxy.async.shared::cta;\n"
        code = f"    @!%{role} bra STEP_DONE;\n"
        if gate_start:
            code += clock_gate("START_GATE")
        code += "    mov.u64 %start, %clock64;\n"
        if timing == "fence":
            code += "    fence.proxy.async.shared::cta;\n"
        else:
            code += spin("%budget" if timing == "spin" else delay)
        if timing:
            # T384's acquire lowers to a scoreboard wait on B300. Require the
            # wait for the view fence before STOP_GATE in each build's SASS.
            code += "    fence.acquire.cta;\n" + clock_gate("STOP_GATE")
            code += "    mov.u64 %now, %clock64;\n    sub.u64 %elapsed, %now, %start;\n"
        return code + "STEP_DONE:\n"

    code = f"""\
.visible .entry {name}(
    .param .align 64 .b8 descriptor[128],
    .param .u32 word0, .param .u32 word1, .param .u32 word2, .param .u32 word3,
    .param .u64 flood_base, .param .u64 timing_out, .param .u64 delay_cycles
)
.reqntid {threads}
{{
    .reg .pred %writer, %issuer, %third, %helper, %more;
    .reg .u32 %thr, %cta, %data<4>, %lane, %warp, %offset, %shared, %iter, %x, %src;
    .reg .u32 %cta_lo, %cta_hi, %gate;
    .reg .u64 %map, %global, %start, %now, %elapsed, %budget, %timing;

"""
    if flood == "shared":
        code += f"    .shared .align 128 .b8 pressure[{(256 - HANDOFF_THREADS) * 128}];\n\n"
    if gate_start or timing:
        code += "    .shared .align 128 .u32 clock_gate;\n\n"
    code += f"""\
    mov.u32 %thr, %tid.x;
    mov.u32 %cta, %ctaid.x;
    setp.eq.u32 %writer, %thr, {writer};
    setp.eq.u32 %issuer, %thr, {issuer};
"""
    if site == "third_after":
        code += f"    setp.eq.u32 %third, %thr, {third};\n"
    if loaded:
        code += f"    setp.ge.u32 %helper, %thr, {HANDOFF_THREADS};\n    @%helper bra.uni FLOOD;\n"
    if timing == "spin":
        code += "    ld.param.u64 %budget, [delay_cycles];\n"
    for word in range(4):
        code += f"    @%writer ld.param.u32 %data{word}, [word{word}];\n"
    # Split the 12-bit CTA index between two bytes of each word, without a carry.
    code += """\
    @%writer and.b32 %cta_lo, %cta, 63;
    @%writer shr.u32 %cta_hi, %cta, 6;
    @%writer mad.lo.u32 %cta_lo, %cta_hi, 256, %cta_lo;
"""
    for word in range(4):
        code += f"    @%writer add.u32 %data{word}, %data{word}, %cta_lo;\n"
    for offset in range(0, 16, 4):
        code += f"    @%writer st.volatile.shared.u32 [tile+{offset}], 0;\n"
    if gate_start or timing:
        code += "    @%writer st.volatile.shared.u32 [clock_gate], 1;\n"
    code += "    @%writer fence.proxy.async.shared::cta;\n"
    if loaded:
        code += "    barrier.cta.sync 1, 256;\n"
    elif not same_lane:
        code += "    bar.sync 1;\n"

    if calibration == "stale":
        # The copy and its wait precede the writer's rendezvous, hence the write.
        code += COPY + barrier

    store = "st.volatile.shared.u32" if calibration == "stale" else "st.shared.u32"
    for word in range(4):
        code += f"    @%writer {store} [tile+{4 * word}], %data{word};\n"
    code += step("writer_before")
    code += step("issuer_before")
    if not same_lane and calibration != "stale":
        code += barrier
    code += step("writer_after")
    code += step("issuer_after")
    code += step("third_after")
    if calibration == "clean":
        code += "    mov.u64 %start, %clock64;\n" + spin(4096)
    if calibration != "stale":
        code += COPY
    if timing:
        code += f"""\
    @!%{role} bra TIMING_DONE;
    ld.param.u64 %timing, [timing_out];
    cvta.to.global.u64 %timing, %timing;
    mad.wide.u32 %timing, %cta, 8, %timing;
    st.global.u64 [%timing], %elapsed;
TIMING_DONE:
"""
    code += "    ret;\n"
    if loaded:
        code += flood_code(flood)
    return code + "}\n", threads


def rows():
    for geometry, flood in [("cross", flood) for flood in FLOODS] + [("adjacent", "quiet")]:
        prefix = f"cross_{flood}" if geometry == "cross" else geometry
        for placement, site in PLACEMENTS:
            yield Row(f"{prefix}_{placement}", geometry, flood, site)
        yield Row(f"{prefix}_cal_stale", geometry, flood, calibration="stale")
        for site in ("writer_before", "issuer_after"):
            yield from matched_rows(f"{prefix}_{site}", f"{prefix}_unfenced", geometry, flood, site)
        if flood != "quiet":
            for role, site in (("writer", "writer_before"), ("issuer", "issuer_after")):
                for delay in (128, 256, 512, 1024):
                    yield Row(f"{prefix}_{role}_spin_{delay}", geometry, flood, site, delay)
    yield Row("single_unfenced", "single", "quiet")
    yield Row("single_fenced", "single", "quiet", "writer_before")
    yield Row("single_cal_clean", "single", "quiet", "writer_before", calibration="clean")
    yield from matched_rows("single_fenced", "single_unfenced", "single", "quiet", "writer_before")


def matched_rows(fenced, unfenced, geometry, flood, site):
    timed = f"{fenced}_timed"
    yield Row(timed, geometry, flood, site, timing="fence")
    yield Row(f"{fenced}_matched_spin", geometry, flood, site, timing="spin",
              comparison=(fenced, unfenced, timed))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    with (args.output / "probe.ptx").open("w") as ptx, (args.output / "rows.tsv").open("w") as manifest:
        ptx.write(HEADER)
        for row in rows():
            code, threads = entry(row)
            ptx.write("\n" + code)
            print(row.name, threads, GLOBAL_BYTES if row.flood == "global" else 0,
                  row.calibration or "measure", row.timing or "-",
                  *(row.comparison or ("-", "-", "-")), sep="\t", file=manifest)


if __name__ == "__main__":
    main()
