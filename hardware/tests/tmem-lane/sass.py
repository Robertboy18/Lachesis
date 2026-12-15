"""HWALLOC1's SASS windows (README.md): usage sass.py listing.sass MODE ISSUER.

ptxas lowers each allocator instruction to an ELECT, a branch `@!P BRA` the non-elected lanes take to the reconvergence
point (a WARPSYNC.ALL, or a BSYNC after a BSSY), and the elected lane's work before it (T294, T631, T725; T1412's
listings). For each such elected branch in the `probe` function this prints one summary line: its kind (alloc: a
UTCATOMSWS.FIND_AND_SET inside; dealloc: a UTCATOMSWS.AND; mma, commit, tcgen05 or other), the STS and ATOMS inside it
with their predicates (an unpredicated STS inside runs in the elected lane alone), and, for an alloc, the control
instructions from the reconvergence point to the first later Tensor Memory instruction, LDS or barrier. Then each
alloc's window in full; then, for each UTCATOMSWS.AND (a dealloc: ptxas lowers it to an ownership check in every lane
and an ELECT/VOTEU loop, T725), the control instructions from the last SYNCS.PHASECHK before it (P3's lane-5 waits),
and that lead-in in full, then the order of
every UTC*, ELECT, LDS, STS, ATOMS, BAR, SYNCS, WARPSYNC, BSSY and BSYNC instruction. It decides nothing: the reading is the README's.
"""
import re
import sys

INSN = re.compile(r"/\*([0-9a-f]{4,})\*/\s+(@!?U?P[0-9T]\s+)?([A-Z][A-Z0-9_.]*)\s*([^;]*);")
CONTROL = ("BSSY", "BSYNC", "WARPSYNC", "BRA", "BRX", "NANOSLEEP", "YIELD", "BAR", "DEPBAR", "VOTE", "ELECT", "SYNCS",
           "CALL", "RET", "EXIT", "BPT", "MEMBAR", "FENCE", "ERRBAR", "CCTL", "UTC")
USE = ("UTCHMMA", "UTCQMMA", "UTCOMMA", "UTCIMMA", "UTCBAR", "LDTM", "STTM", "LDS", "BAR", "UTCATOMSWS")
TRACE = ("UTC", "ELECT", "LDS", "STS", "ATOMS", "BAR", "SYNCS", "WARPSYNC", "BSYNC", "BSSY", "LDTM", "STTM")


def parse(path):
    insns, inside = [], False
    for line in open(path, encoding="utf-8", errors="replace"):
        if "Function :" in line:
            inside = line.split("Function :")[1].strip() == "probe"
            continue
        m = INSN.search(line) if inside else None
        if m:
            insns.append((int(m.group(1), 16), (m.group(2) or "").strip(), m.group(3), m.group(4).strip()))
    return insns


def text(i, insn):
    addr, pred, op, args = insn
    return f"{i:5d} /*{addr:04x}*/ {pred:7s} {op} {args}"


def branches(insns):
    """Each ELECT P whose `@!P BRA target` follows within eight instructions: (elect, branch, reconvergence point)."""
    index = {x[0]: i for i, x in enumerate(insns)}
    for i, x in enumerate(insns):
        if not x[2].startswith("ELECT") or x[1]:
            continue
        p = x[3].split(",")[0].strip()
        for j in range(i + 1, min(i + 9, len(insns))):
            if insns[j][1] == f"@!{p}" and insns[j][2].startswith("BRA"):
                target = int(insns[j][3].split(",")[-1].strip().split()[0], 16)
                if target in index:
                    yield i, j, index[target]
                break


def kind(insns, lo, hi):
    ops = [x[2] for x in insns[lo:hi]]
    for name, test in (("alloc", lambda o: o.startswith("UTCATOMSWS") and "FIND_AND_SET" in o),
                       ("dealloc", lambda o: o.startswith("UTCATOMSWS") and ".AND" in o),
                       ("mma", lambda o: o.startswith(("UTCHMMA", "UTCQMMA", "UTCOMMA", "UTCIMMA"))),
                       ("commit", lambda o: o.startswith("UTCBAR")), ("tcgen05", lambda o: o.startswith("UTC"))):
        if any(test(o) for o in ops):
            return name
    return "other"


def main():
    path, mode, issuer = sys.argv[1], sys.argv[2], sys.argv[3]
    insns = parse(path)
    if not insns:
        print(f"sass_window=NONE no probe function in {path}")
        return 1
    found = list(branches(insns))
    print(f"sass_window mode={mode} issuer={issuer} elected_branches={len(found)} insns={len(insns)}")
    allocs, frees = [], []
    for k, (e, b, r) in enumerate(found):
        what = kind(insns, b, r)
        inner = [f"{insns[j][2]}@{j}[{insns[j][1] or 'unpred'}]" for j in range(b, r)
                 if insns[j][2].startswith(("STS", "ATOMS"))]
        line = f"branch{k} {what}: ELECT@{e} ({insns[e][3]}) BRA@{b} reconverge@{r}={insns[r][2]} inside: {' '.join(inner) or '-'}"
        if what == "alloc":
            use = next((j for j in range(r, min(r + 200, len(insns))) if insns[j][2].startswith(USE)), r)
            ctl = [f"{insns[j][2]}@{j}[{insns[j][1] or 'all'}]" for j in range(r, use)
                   if insns[j][2].startswith(CONTROL)]
            line += f" | after: {' '.join(ctl) or '-'} first_use={insns[use][2]}@{use}[{insns[use][1] or 'all'}]"
            allocs.append((k, e, use))
        print(line)
    for k, f in enumerate(j for j, x in enumerate(insns) if x[2].startswith("UTCATOMSWS") and ".AND" in x[2]):
        start = next((j for j in range(f - 1, max(f - 160, -1), -1) if insns[j][2].startswith("SYNCS.PHASECHK")),
                     max(f - 40, 0))
        ctl = [f"{insns[j][2]}@{j}[{insns[j][1] or 'all'}]" for j in range(start, f) if insns[j][2].startswith(CONTROL)]
        print(f"dealloc{k}: UTCATOMSWS.AND@{f}[{insns[f][1] or 'all'}] from {insns[start][2]}@{start}: {' '.join(ctl)}")
        frees.append((k, start, f))
    for k, e, use in allocs:
        print(f"\n-- branch{k} alloc window --")
        for j in range(e, use + 1):
            print(text(j, insns[j]))
    for k, start, f in frees:
        print(f"\n-- dealloc{k} lead-in --")
        for j in range(start, f + 1):
            print(text(j, insns[j]))
    print("\n-- order --")
    for j, x in enumerate(insns):
        if x[2].startswith(TRACE):
            print(text(j, x))
    return 0


if __name__ == "__main__":
    sys.exit(main())
