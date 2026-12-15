#!/usr/bin/env python3
"""Check SASS instruction sites and show the predicates and branches for path review."""

import re
import sys
from pathlib import Path

from probe import LANES, rows


FUNCTION = re.compile(r"^\s*Function\s*:\s*(\w+)")
INSTRUCTION = re.compile(r"^\s*/\*[0-9a-fA-F]+\*/\s*(?:@!?\w+\s+)?([A-Z][A-Z0-9_.]*)\s*(.*?);")
SITE = (
    "STS", "STG", "FENCE", "MEMBAR", "BAR.", "UTMASTG", "UBLKCP", "UTMAC",
    "DEPBAR", "ERRBAR", "BRA", "EXIT", "BSSY", "BSYNC", "ISETP", "UISETP", "S2R", "S2UR", "CS2R",
    "LDS", "NOP", "ST.E",
)


def read_sass(path):
    sections = {}
    current = None
    for line in path.read_text().splitlines():
        function = FUNCTION.match(line)
        if function:
            current = sections.setdefault(function[1], [])
        match = INSTRUCTION.match(line)
        if current is not None and match:
            current.append((*match.groups(), line.split(";", 1)[0].strip()))
    return sections


def check(code, row):
    geometry, flood, site = row.geometry, row.flood, row.site
    delayed = row.delay or row.timing == "spin"
    probe_fence = site is not None and not delayed
    def indices(predicate):
        return [i for i, (op, args, _) in enumerate(code) if predicate(op, args)]

    def sync(number):
        return indices(lambda op, args: op.startswith("BAR.SYNC") and
                       args.partition(",")[0].strip() in (str(number), hex(number)))

    setup, handoff = sync(1), sync(0)
    fences = indices(lambda op, _: op.startswith("FENCE.VIEW.ASYNC.S"))
    copy = indices(lambda op, _: op.startswith("UTMASTG.2D"))
    stores = indices(lambda op, _: op.startswith("STS"))
    waits = indices(lambda op, _: op.startswith("DEPBAR"))
    yield from (
        name for want, values, name in (
            (int(geometry != "single"), setup, "setup barrier 1"),
            (int(geometry != "single"), handoff, "handoff barrier 0"),
            (1 + int(probe_fence), fences, "shared async fence count"),
            (1, copy, "2D tensor store"),
        ) if len(values) != want
    )
    if row.timing or delayed:
        clocks = indices(lambda op, args: op in ("CS2R", "S2R", "S2UR") and "SR_CLOCK" in args)
        if len(clocks) < 2 + int(row.timing == "spin"):
            yield "clock reads"
    if not fences or not copy:
        return
    if not any(i < fences[0] for i in stores):
        yield "shared prefill before its fence"
    if setup and not fences[0] < setup[0] < copy[0]:
        yield "setup after prefill fence and before copy"
    if not any(i > copy[0] for i in waits):
        yield "dependency wait after copy"
    ready = setup[0] if setup else fences[0]
    if handoff:
        if row.calibration == "stale":
            if not copy[0] < handoff[0] or not any(copy[0] < i < handoff[0] for i in waits):
                yield "early copy and wait before handoff"
            if not any(i > handoff[0] for i in stores):
                yield "delayed writer after handoff"
        else:
            if not handoff[0] < copy[0]:
                yield "handoff before copy"
            if not any(ready < i < handoff[0] for i in stores):
                yield "fresh writer before handoff"
        if probe_fence and len(fences) == 2:
            if site.endswith("_before") and not fences[0] < fences[1] < handoff[0]:
                yield "probe fence before handoff"
            if site == "writer_before" and not any(ready < i < fences[1] for i in stores):
                yield "writer fence after fresh stores"
            if site.endswith("_after") and not handoff[0] < fences[1]:
                yield "probe fence after handoff"
            if site == "issuer_after" and not fences[1] < copy[0]:
                yield "issuer fence before copy"
    elif geometry == "single":
        if not any(fences[0] < i < copy[0] for i in stores):
            yield "fresh writer before copy"
        if len(fences) == 2 and not any(fences[0] < i < fences[1] < copy[0] for i in stores):
            yield "single-lane probe fence between fresh write and copy"
    if flood != "quiet":
        op_prefix = "STS" if flood == "shared" else "STG"
        if not any(op.startswith("BAR.AR") for op, _, _ in code):
            yield "helper arrive at setup"
        if sum(op.startswith(op_prefix) for op, _, _ in code) < 8:
            yield "flood stores present"


def main():
    sections = read_sass(Path(sys.argv[1]))
    reviewed = 0
    for row in rows():
        code = sections.get(row.name, [])
        notes = list(check(code, row))
        reviewed += bool(notes)
        result = "review " + ", ".join(notes) if notes else "sites-present"
        writer, issuer, third = LANES[row.geometry]
        probe_tid = "none"
        if row.site and not row.delay and row.timing != "spin":
            probe_tid = {"writer": writer, "issuer": issuer, "third": third}[row.site.split("_")[0]]
        print(f"{row.name} {result} expected_prefill_fence_tid={writer} "
              f"expected_probe_fence_tid={probe_tid} expected_copy_tid={issuer}")
        for op, _, line in code:
            if op.startswith(SITE):
                print(f"  {line}")
    print(f"site_review_rows={reviewed} (see README for path and scoreboard review)")
    return 3 if reviewed else 0


if __name__ == "__main__":
    sys.exit(main())
