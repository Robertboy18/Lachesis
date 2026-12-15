"""drain.py ROWRE SASS...: for each kernel whose mangled name matches ROWRE (bar-war, mbar-phase and bar-peer kernels),
whether the flood still stands ahead of the measured access X when X issues. X is the first memory access after a
%clock64 read (CS2R SR_CLOCKLO) with no unconditional branch, SYNCS, BAR or EXIT between (as audit.py). The flood is the
accesses before X back to the trial's start (an unconditional branch, a full-CTA or cluster barrier); a flood load is
drained before X when an instruction after it and before X waits on its write scoreboard (wait mask, bits 52-57 of the
second word). Prints the flood size, its loads, how many were drained and how many follow the last drained one. Stores
set no scoreboard on completion, so a store flood is never drained by a wait. ptxas once hoisted the flood's consumers
above X (mbar-phase before its consumers started from a clock read after the arrive): drained=64 there."""
import re, sys
ACC = re.compile(r"^(@!?U?P\w+ )?(LDG|STG|LDS|STS|LD|ST)\b")
STOP = re.compile(r"^(BRA|SYNCS|BAR|EXIT|UCGABAR)|^@!?U?P\w+ (SYNCS|BAR|EXIT)")
START = re.compile(r"^(BRA|BAR\.SYNC(\.DEFER_BLOCKING)? 0x[02]\b|UCGABAR)")
def parse(path):
    funcs, cur, pend = {}, None, None
    for line in open(path):
        m = re.search(r"Function : (\S+)", line)
        if m: cur = funcs.setdefault(m.group(1), []); pend = None; continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]+) \*/", line)
        if m and cur is not None: pend = [int(m.group(1), 16), m.group(2), int(m.group(3), 16), 0]; cur.append(pend); continue
        m = re.match(r"\s*/\* (0x[0-9a-f]+) \*/\s*$", line)
        if m and pend is not None: pend[3] = int(m.group(1), 16); pend = None
    return funcs
rowre = re.compile(sys.argv[1])
for path in sys.argv[2:]:
    for name, ins in parse(path).items():
        if not rowre.search(name): continue
        xi = None
        for c in [k for k, x in enumerate(ins) if "SR_CLOCKLO" in x[1]]:
            k = next((k for k in range(c + 1, min(c + 40, len(ins))) if ACC.match(ins[k][1]) or STOP.search(ins[k][1])), None)
            if k is not None and ACC.match(ins[k][1]): xi = k
        if xi is None: print(path.split('/')[-1], name, "NO X"); continue
        k = xi - 1; flood = []
        while k >= 0 and not START.match(ins[k][1]):
            if ACC.match(ins[k][1]): flood.append(k)
            k -= 1
        loads = [f for f in sorted(flood) if ACC.match(ins[f][1]).group(2).startswith("LD")]
        drained = set()
        for f in loads:
            s = (ins[f][3] >> 46) & 7
            if s != 7 and any(((ins[kk][3] >> 52) >> s) & 1 for kk in range(f + 1, xi)): drained.add(f)
        last = max(drained) if drained else None
        print(path.split('/')[-1], name, f"flood={len(flood)} loads={len(loads)} drained={len(drained)}",
              f"after_last_drained={len([f for f in loads if last is None or f > last])}")
