"""Read line-annotated SASS from nvdisasm -g -hex and identify the probe windows."""

import argparse
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re


FUNCTION = re.compile(r"^\.text\.(\w+):")
LINE = re.compile(r'//## File "overlap-order\.ptx", line (\d+)')
INSN = re.compile(r"\s*/\*([0-9a-f]+)\*/\s+(.*?)\s*;\s*/\* 0x[0-9a-f]+ \*/")
CTRL = re.compile(r"\s*/\* (0x[0-9a-f]{16}) \*/\s*$")
BLOCKS = ("MEMBAR", "FENCE", "BAR.", "CCTL", "SYNCS", "DEPBAR", "ERRBAR", "UCGABAR", "CGAERRBAR")
CONTROL = ("BRA", "BRX", "JMP", "JMX", "CALL", "EXIT", "RET", "BSSY", "BSYNC")


@dataclass(frozen=True)
class Instruction:
    address: str
    line: int
    text: str
    control: int

    @property
    def op(self):
        return re.sub(r"^@\S+\s+", "", self.text).split()[0]

    @property
    def read_barrier(self):
        return self.control >> 49 & 7

    @property
    def write_barrier(self):
        return self.control >> 46 & 7

    @property
    def waits(self):
        return self.control >> 52 & 63

    @property
    def width(self):
        return next((int(x) // 8 for x in self.op.split(".") if x in ("8", "16", "64", "128")), 4)

    def describe(self):
        return (f"{self.address} line={self.line} {self.text} "
                f"[rb={self.read_barrier} wb={self.write_barrier} wait=0x{self.waits:02x}]")


def functions(sass):
    result = {}
    name, line, pending = None, 0, None
    with sass.open() as listing:
        for row in listing:
            if (match := FUNCTION.match(row)):
                name, line = match[1], 0
                result[name] = []
            elif row.lstrip().startswith(".section"):
                name = None
            if name is None:
                continue
            if (match := LINE.search(row)):
                line = int(match[1])
            elif (match := INSN.match(row)):
                pending = match[1], line, " ".join(match[2].split())
            elif pending and (match := CTRL.fullmatch(row)):
                result[name].append(Instruction(*pending, int(match[1], 16)))
                pending = None
    return result


def sites(ins, line, op):
    return [i for i, x in enumerate(ins) if x.line == line and x.op.startswith(op)]


def pair_widths(name):
    widths = (8, 16) if "_vector_" in name else (4, 8)
    return widths if "_narrow_first_" in name else widths[::-1]


def same_thread(name, mode, ins, suffix):
    first, second = pair_widths(name)
    operations = [(101, mode[:2].upper() + suffix, first),
                  (102, mode[-2:].upper() + suffix, second)]
    found = [sites(ins, line, op) for line, op, _ in operations]
    site_details = [ins[i].describe() for indices in found for i in indices]
    if any(len(indices) != 1 for indices in found):
        return "changed", "paired source sites elided, split or redistributed", site_details
    left, right = (indices[0] for indices in found)
    if [ins[left].width, ins[right].width] != [first, second]:
        return "changed", "access widths changed", site_details
    if left >= right:
        return "reordered", "the second access precedes the first in SASS", site_details
    window = ins[left + 1:right + 1]
    detail = [x.describe() for x in ins[left:right + 1]]
    if any(x.op.startswith(CONTROL) for x in ins[left + 1:right]):
        return "review", "control flow inside the pair", detail
    if any(x.op.startswith(BLOCKS) for x in window):
        return "CO", "intervening fence, barrier, cache control or dependency barrier", detail
    wb, rb = ins[left].write_barrier, ins[left].read_barrier
    if wb != 7 and any(x.waits >> wb & 1 for x in window):
        return "CO", "second access held by the first access's write scoreboard", detail
    if rb != 7 and any(x.waits >> rb & 1 for x in window):
        return "open", "pair present with an operand-read scoreboard wait", detail
    return "open", "pair present with no completion wait", detail


def message(name, ins, suffix):
    writer_width, reader_width = pair_widths(name)
    want = ((201, "ST" + suffix, writer_width), (202, "ST" + suffix, 4),
            (211, "LD" + suffix, 4), (212, "LD" + suffix, reader_width))
    found = [sites(ins, line, op) for line, op, _ in want]
    if any(len(indices) != 1 for indices in found):
        return "review", "flag or data sites missing, split or duplicated", [
            ins[i].describe() for indices in found for i in indices]
    data_w, flag_w, flag_r, data_r = (indices[0] for indices in found)
    seen = [ins[i].width for i in (data_w, flag_w, flag_r, data_r)]
    if seen != [size for _, _, size in want]:
        return "changed", "flag or data widths changed", [ins[i].describe() for i in (data_w, flag_w, flag_r, data_r)]
    if data_w >= flag_w or flag_r >= data_r:
        return "review", "layout reverses flag and data on a participant; inspect its control flow", [
            ins[i].describe() for i in (data_w, flag_w, flag_r, data_r)]
    windows = [ins[data_w:flag_w + 1], ins[flag_r:data_r + 1]]
    detail = [x.describe() for window in windows for x in window]
    barriers = sorted({x.op for window in windows for x in window if x.op.startswith(BLOCKS)})
    status = "flag-lowering" if name.endswith("_release_acquire") else "control"
    if barriers:
        detail_text = "flag/data window contains " + ", ".join(barriers)
    else:
        detail_text = "flag/data sites preserved with no explicit fence or cache control in their windows"
    return status, detail_text, detail


def visibility(name, ins, suffix):
    store = sites(ins, 301, "ST" + suffix)
    load = sites(ins, 311, "LD" + suffix)
    detail = [x.describe() for x in ins if x.line in (300, 301, 302, 310, 311, 312, 313)]
    place = {line: [i for i, x in enumerate(ins) if x.line == line and "SR_GLOBALTIMER" in x.text]
             for line in (300, 302, 310, 313)}
    if len(store) != 1 or len(load) != 1 or any(not indices for indices in place.values()):
        return "review", "sample sites or timestamp instructions missing or duplicated", detail
    if ins[store[0]].width != pair_widths(name)[0] or ins[load[0]].width != 4:
        return "changed", "sample access widths changed", detail
    if not (max(place[300]) < store[0] < min(place[302]) and max(place[310]) < load[0] < min(place[313])):
        return "review", "timestamp layout does not bracket the store and sample", detail
    if ins[store[0]].write_barrier != 7:
        wb = ins[store[0]].write_barrier
        if any(x.waits >> wb & 1 for x in ins[store[0] + 1:max(place[302]) + 1]):
            return "CO", "the post-store clock waits on store completion", detail
    return "timing", "timestamp sites bracket the accesses in layout; inspect fresh-value branch", detail


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sass", type=Path)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    insns = functions(args.sass)
    totals = Counter()
    with args.out.open("w") as report:
        for row in args.manifest.read_text().splitlines():
            name, mode, space, *_ = row.split()
            suffix = "G" if space == "global" else "S"
            audit = {"mp": message, "vis": visibility}.get(mode)
            ins = insns.get(name, ())
            if not ins:
                status, reason, detail = "review", "entry missing from listing", []
            elif audit:
                status, reason, detail = audit(name, ins, suffix)
            else:
                status, reason, detail = same_thread(name, mode, ins, suffix)
            print(f"{name}\t{status}\t{reason}", file=report)
            for line in detail:
                print("  " + line, file=report)
            totals[status] += 1
    for status, count in sorted(totals.items()):
        print(f"{status}={count}")


if __name__ == "__main__":
    main()
