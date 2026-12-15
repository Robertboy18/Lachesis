"""sass.py's failure check (README.md): usage mutate.py OUT SCRATCH

For each <version>/ listing of the plain and fenced dealloc, alloc and relinquish rows under OUT (run.sh's output),
writes edited copies to the new directory SCRATCH and runs sass.py on each, which must not read them kept:
- swap: the op's text exchanged with one arm's wait (BAR.SYNC 5; UCGABAR_WAIT; BAR.SYNC 0x0; for the mbarrier the
  instruction before the first PHASECHK), addresses and control words left: crossed, exit 1.
- guarded: a guarded BAR.SYNC 5 in place of the instruction before the alloc or relinquish: crossed, exit 1.
- clobber: the first PHASECHK sets P6 instead, so its branch tests a stale predicate: crossed, exit 1.
- nowait: the LDTM's scoreboard bit cleared from every wait mask: ldtm_wait=after, exit 1.
- callee: the op moved to the first CALL's target, a NOP in its place: UNDECIDED, exit 3.
- control: the op's text exchanged with the next non-control instruction's: kept, exit 0.
Prints one line per edit and exits 0 when every edit gets its expected exit status.
"""
import os
import re
import subprocess
import sys

LINE = re.compile(r"(\s*/\*([0-9a-f]{4,})\*/\s+)(.*?;)(\s*/\* 0x[0-9a-f]{16} \*/\s*)$")
CTRL = re.compile(r"(\s*/\* )(0x[0-9a-f]{16})( \*/\s*)$")
HERE = os.path.dirname(os.path.abspath(__file__))
OPS = {"dealloc": lambda t: t.startswith("UTCATOMSWS.AND"), "alloc": lambda t: "FIND_AND_SET" in t,
       "relinquish": lambda t: t.startswith("UVIRTCOUNT.DEALLOC")}
BAR5 = lambda t: t.startswith("BAR.SYNC") and " 0x5," in t
FLOW = re.compile(r"(@\S+\s+)?(BRA|BAR|SYNCS|UCGABAR|CALL|EXIT|RET|UTC|UVIRT|WARPSYNC|BSYNC|BSSY|ELECT|NOP)")
ROWS = [("bar_dealloc", "dealloc", "bar"), ("cluster_dealloc", "dealloc", "cluster"),
        ("mbar_dealloc", "dealloc", "mbar"), ("bar_alloc", "alloc", "bar"), ("bar_relinquish", "relinquish", "bar")]


def edits(op, barrier):
    """(name, expected exit, edit(lines, insns, op index) -> bool) for a row."""
    def swap_with(pick):
        def edit(lines, insns, a):
            b = pick(lines, insns, a)
            if b is None:
                return False
            ma, mb = LINE.match(lines[a]), LINE.match(lines[b])
            lines[a] = ma.group(1) + mb.group(3) + ma.group(4)
            lines[b] = mb.group(1) + ma.group(3) + mb.group(4)
            return True
        return edit

    def first(pred):
        return lambda lines, insns, a: next((k for k in insns if pred(LINE.match(lines[k]).group(3))), None)

    def before_phasechk(lines, insns, a):
        n = next((n for n, k in enumerate(insns) if "PHASECHK" in LINE.match(lines[k]).group(3)), None)
        return insns[n - 1] if n else None

    def neighbour(lines, insns, a):
        return next((k for k in insns if k > a and not FLOW.match(LINE.match(lines[k]).group(3))), None)

    def guarded(lines, insns, a):
        k = insns[insns.index(a) - 1]
        m = LINE.match(lines[k])
        if FLOW.match(m.group(3)):
            return False
        lines[k] = m.group(1) + "@P6 BAR.SYNC.DEFER_BLOCKING 0x5, 0xa0 ;" + m.group(4)
        return True

    def clobber(lines, insns, a):
        k = next((k for k in insns if "PHASECHK" in LINE.match(lines[k]).group(3)), None)
        if k is None:
            return False
        m = LINE.match(lines[k])
        lines[k] = m.group(1) + re.sub(r"(PHASECHK\S* )U?P\d", r"\1P6", m.group(3), count=1) + m.group(4)
        return True

    def nowait(lines, insns, a):
        loads = [k for k in insns if LINE.match(lines[k]).group(3).startswith("LDTM")]
        if not loads:
            return False
        wb = (int(CTRL.match(lines[loads[0] + 1]).group(2), 16) >> 46) & 7
        for k in insns:
            m = CTRL.match(lines[k + 1])
            hi = int(m.group(2), 16) & ~(1 << (52 + wb))
            lines[k + 1] = m.group(1) + f"0x{hi:016x}" + m.group(3)
            t = LINE.match(lines[k])
            if re.match(rf"DEPBAR\S* SB{wb}, 0x0\b", t.group(3)):
                lines[k] = t.group(1) + "NOP ;" + t.group(4)
        return True

    def callee(lines, insns, a):
        calls = [LINE.match(lines[k]).group(3) for k in insns if LINE.match(lines[k]).group(3).startswith("CALL")]
        addr = int(re.search(r"0x[0-9a-f]+", calls[0]).group(0), 16) if calls else None
        target = next((k for k in insns if int(LINE.match(lines[k]).group(2), 16) == addr), None)
        if target is None:
            return False
        ma, mt = LINE.match(lines[a]), LINE.match(lines[target])
        lines[target] = mt.group(1) + ma.group(3) + mt.group(4)
        lines[a] = ma.group(1) + "NOP ;" + ma.group(4)
        return True

    out = []
    if barrier == "bar":
        out.append(("swap BAR.SYNC 5", 1, swap_with(first(BAR5))))
    elif barrier == "cluster":
        out.append(("swap UCGABAR_WAIT", 1, swap_with(first(lambda t: t.startswith("UCGABAR_WAIT")))))
        out.append(("swap BAR.SYNC 0x0", 1, swap_with(first(lambda t: re.match(r"BAR.SYNC\S* 0x0 ;", t)))))
    else:
        out.append(("swap before PHASECHK", 1, swap_with(before_phasechk)))
        out.append(("clobber PHASECHK", 1, clobber))
    if op != "dealloc":
        out.append(("guarded BAR.SYNC 5", 1, guarded))
    else:
        out.append(("nowait LDTM", 1, nowait))
    out.append(("callee", 3, callee))
    out.append(("control", 0, swap_with(neighbour)))
    return out


def main():
    if len(sys.argv) != 3 or os.path.exists(sys.argv[2]):
        print(__doc__)
        return 2
    src, scratch = sys.argv[1], sys.argv[2]
    os.makedirs(scratch)
    failures = 0
    for version in sorted(os.listdir(src)):
        for row, op, barrier in ROWS:
            for variant in (row, row + "_fenced"):
                path = os.path.join(src, version, f"tmem-inplace-{variant}.sass")
                if not os.path.exists(path):
                    continue
                for name, expected, edit in edits(op, barrier):
                    lines = open(path, encoding="utf-8", errors="replace").read().split("\n")
                    inside, insns = False, []
                    for k, line in enumerate(lines):
                        if "Function :" in line:
                            inside = line.split("Function :")[1].strip() == "probe"
                        elif inside and LINE.match(line):
                            insns.append(k)
                    a = next((k for k in insns if OPS[op](LINE.match(lines[k]).group(3))), None)
                    if a is None or not edit(lines, insns, a):
                        print(f"{version} {variant} {name}: not applicable")
                        continue
                    out = os.path.join(scratch, f"{version}-{variant}-{name.replace(' ', '_')}.sass")
                    open(out, "w", encoding="utf-8").write("\n".join(lines))
                    r = subprocess.run([sys.executable, "-I", "-B", os.path.join(HERE, "sass.py"), out, op, barrier,
                                        "0", "5"], capture_output=True, text=True)
                    head = r.stdout.split("\n")[0]
                    order = re.search(r"order=(\S+)", head)
                    ldtm = re.search(r"ldtm_wait=(\S+)", head)
                    ok = r.returncode == expected
                    failures += not ok
                    print(f"{version} {variant} {name}: exit={r.returncode} expected={expected} "
                          f"order={order.group(1) if order else '?'} ldtm_wait={ldtm.group(1) if ldtm else '-'}"
                          f"{'' if ok else ' FAIL'}")
    print(f"mutate failures={failures}")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
