#!/usr/bin/env python3
"""Check that each kernel of the NaN-extremum probe computes its instruction with one hardware min/max.

Usage: audit.py SASS_FILE   (cuobjdump --dump-sass or nvdisasm output of the cubin)

Per kernel k_<name> it requires: exactly one HMNMX2, HMNMX or FMNMX instruction; its modifiers carry
NAN iff the PTX has .NaN, FTZ iff it has .ftz, BF16 iff the format is bf16; its last operand is PT for
min and !PT for max; its three register operands are registers (no immediate or constant bank, so no
constant fold); at least two LDG precede it and an STG follows it. Any other shape is UNDECIDED: read
the listing, since the SASS spelling of the half-format min/max is not assumed beyond this.
Kernels k_fold_<name> are the constant-folding variants (operands are immediates): each is reported
FOLDED (no min/max instruction left, only constants stored) or COMPUTED (the instruction survives, with
the count over the case count), and never fails the audit unless it is missing. Exit status 0 only if
every kernel passes.
"""

from pathlib import Path
import re
import sys

import cases

INSTRUCTION = re.compile(r"^\s*/\*([\da-f]+)\*/\s*(@!?U?P\w+\s+)?([\w.]+)\s*([^;]*);", re.I)
FUNCTION = re.compile(r"^\s*Function\s*:\s*(\S+)", re.M)
REGISTER = re.compile(r"-?\|?U?R\d+\|?(\.\w+)*")
EXTREMUM = {"HMNMX2", "HMNMX", "FMNMX"}


def instructions(text):
    out = []
    for line in text.splitlines():
        m = INSTRUCTION.match(line)
        if m:
            addr, pred, op, args = m.groups()
            out.append((int(addr, 16), pred, op, [x.strip() for x in args.split(",")] if args.strip() else []))
    return out


def check(instr, body):
    name, op, fmt, packed, ext, nanmod = instr
    ins = instructions(body)
    found = [i for i in ins if i[2].split(".")[0] in EXTREMUM]
    if len(found) != 1:
        return "UNDECIDED", f"{len(found)} min/max instructions: " + "; ".join(f"{i[2]} {','.join(i[3])}" for i in found)
    addr, pred, mnemonic, args = found[0]
    mods = set(mnemonic.split(".")[1:])
    shown = f"{mnemonic} {', '.join(args)} at {addr:#x}"
    if pred:
        return "UNDECIDED", f"{shown} is predicated ({pred.strip()})"
    want = {"NAN": nanmod, "FTZ": ".ftz" in op, "BF16": fmt == "bf16"}
    bad = [f"{k} {'missing' if w else 'present'}" for k, w in want.items() if (k in mods or (k == "BF16" and any("BF16" in m for m in mods))) != w]
    if bad:
        return "FAIL", f"{shown}: {', '.join(bad)}"
    if not args or args[-1] != ("PT" if ext == "min" else "!PT"):
        return "UNDECIDED", f"{shown}: last operand is not {'PT' if ext == 'min' else '!PT'} (min/max selector)"
    if len(args) < 4 or not all(REGISTER.fullmatch(a) for a in args[:3]):
        return "FAIL", f"{shown}: an operand is not a register (constant folded or immediate)"
    loads = [i for i in ins if i[0] < addr and i[2].startswith("LDG")]
    stores = [i for i in ins if i[0] > addr and i[2].startswith("STG")]
    if len(loads) < 2 or not stores:
        return "UNDECIDED", f"{shown}: {len(loads)} LDG before and {len(stores)} STG after it"
    return "PASS", shown


def fold_state(instr, body):
    """FOLDED if no min/max instruction survives, COMPUTED if one does; never a failure."""
    ins = instructions(body)
    found = [i for i in ins if i[2].split(".")[0] in EXTREMUM]
    stores = [i for i in ins if i[2].startswith("STG")]
    total = len(cases.cases_for(instr))
    state = "COMPUTED" if found else "FOLDED"
    detail = f"{len(found)} min/max instructions for {total} cases, {len(stores)} STG"
    if found:
        detail += ": " + found[0][2] + " " + ", ".join(found[0][3])
    return f"{state} ({detail})"


def main(path):
    parts = FUNCTION.split(Path(path).read_text())
    bodies = dict(zip(parts[1::2], parts[2::2]))
    status = 0
    for instr in cases.ALL:
        key = "k_" + instr[0]
        if key not in bodies:
            verdict, why = "FAIL", "kernel not in the SASS"
        elif instr[0].startswith("fold_"):
            print(f"{fold_state(instr, bodies[key]):9s} {instr[1]:20s} {key}")
            continue
        else:
            verdict, why = check(instr, bodies[key])
        print(f"{verdict:9s} {instr[1]:20s} {key}: {why}")
        status |= verdict != "PASS"
    print("AUDIT", "FAIL" if status else "PASS")
    return status


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1]))
