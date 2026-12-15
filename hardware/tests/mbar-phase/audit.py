#!/usr/bin/env python3
"""audit.py SASS...: for each row kernel of mbar-phase/test.cu (kern<CL,D,DIR,Q,M>) or bar-peer/test.cu (kern<DIR,Q,M,F2>)
or bar-peer/test.cu's separated shape (ksep<DIR,Q,M,F2>, signal `BAR.ARV 0x1`) in each cuobjdump SASS file, find A's measured access X (the first memory access after a %clock64 read, CS2R SR_CLOCKLO, with no unconditional branch, SYNCS, BAR or EXIT between,
that is not the spin's) and A's signal S: the mbarrier arrive (SYNCS.ARRIVE) in mbar-phase, `BAR.SYNC... 0x1` in bar-peer.
Prints the order of the flood accesses (F, counted between the trial loop's start and X), X and S around X, and `xwait`:
the first instruction from X up to and including S whose wait mask (bits 52-57 of the second word) holds the scoreboard
X's load writes (bits 46-48) when X is a load and S follows X (none: nothing before the signal waits for X's data, so the
order is the machine's); the instructions between X and S that order memory (MEMBAR, FENCE, ERRBAR, CCTL) are listed."""
import re, sys
def funcs(path):
    cur, name, pend = None, None, None
    for line in open(path):
        m = re.search(r"Function : (\S+)", line)
        if m:
            if name: yield name, cur
            name, cur, pend = m.group(1), [], None
            continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]+) \*/", line)
        if m and cur is not None:
            pend = [int(m.group(1), 16), m.group(2), int(m.group(3), 16), 0]; cur.append(pend); continue
        m = re.match(r"\s*/\* (0x[0-9a-f]+) \*/\s*$", line)
        if m and pend is not None: pend[3] = int(m.group(1), 16); pend = None
    if name: yield name, cur
def ctl(hi): return (hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 0x3f
ACC = re.compile(r"^(@!?P\d+ )?(LDG|LDS|LD|STG|STS|ST)(\.[A-Z0-9.]+)?\s")
STOP = re.compile(r"^(BRA|SYNCS|BAR|EXIT|UCGABAR)|^@!?U?P\w+ (SYNCS|BAR|EXIT)")   # a clock read whose next access lies past one of these (a predicated branch aside) is not X's
ORD = re.compile(r"^(@!?P\d+ )?(MEMBAR|FENCE|ERRBAR|CGAERRBAR|CCTL)")
MB = ["q", "cal_pre", "cal_mid", "part", "part_cal", "cal_spin", "sq", "scal_pre", "scal_mid", "scal_spin"]
BP = ["q", "cal_pre", "part", "part_cal", "cal_spin", "cal_post"]
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        m = re.match(r"_Z4kernILi(\d)ELi(\d)ELi(\d)ELi(\d+)ELi(\d)E", name)
        n = re.match(r"_Z4kernILi(\d)ELi(\d+)ELi(\d)ELi(\d)E", name)
        if m:
            CL, D, DIR, Q, M = map(int, m.groups()); peer = False
            tag = f"{MB[M]}_{'cl' if CL else 'cta'}_d{'gs'[D]}_{'war' if DIR == 0 else 'raw'}_q{Q}"
            sig = re.compile(r"SYNCS\.ARRIVE\.TRANS64(\.RED)?\.A1T0 RZ, \[")
        elif n:
            DIR, Q, M, F2 = map(int, n.groups()); peer = True
            tag = f"{BP[M]}_{'st' if DIR == 0 else 'ld'}_q{Q}_f2{'gs'[F2]}"
            sig = re.compile(r"BAR\.SYNC(\.DEFER_BLOCKING)? 0x1,")
        elif re.match(r"_Z4ksepILi(\d)ELi(\d+)ELi(\d)ELi(\d)E", name):
            DIR, Q, M, F2 = map(int, re.match(r"_Z4ksepILi(\d)ELi(\d+)ELi(\d)ELi(\d)E", name).groups()); peer = True
            tag = "s" + f"{BP[M]}_{'st' if DIR == 0 else 'ld'}_q{Q}_f2{'gs'[F2]}"
            sig = re.compile(r"BAR\.ARV 0x1,")
        else:
            continue
        clocks = [k for k, x in enumerate(ins) if "SR_CLOCKLO" in x[1]]
        xi = None
        for c in clocks:
            k = next((k for k in range(c + 1, min(c + 40, len(ins))) if ACC.match(ins[k][1]) or STOP.search(ins[k][1])), None)
            if k is not None and ACC.match(ins[k][1]): xi = k
        if xi is None: print(f"{path.split('/')[-1]} {tag}: NO X"); continue
        kind = ACC.match(ins[xi][1]).group(2)
        # A's flood: same-kind-family accesses before X back to the trial loop's start (the previous signal or branch target)
        fam = ins[xi][1].split()[1 if ins[xi][1].startswith("@") else 0].split(".")[0]
        k = xi - 1; nf = 0
        while k >= 0 and not re.match(r"^(@!?P\d+ )?BRA", ins[k][1]) and not sig.search(ins[k][1]):
            if ACC.match(ins[k][1]): nf += 1
            k -= 1
        sb = [k2 for k2 in range(max(0, xi - 4 * Q - 80), xi) if sig.search(ins[k2][1])]
        sa = next((k2 for k2 in range(xi + 1, min(len(ins), xi + 40)) if sig.search(ins[k2][1])), None)
        before = bool(sb) and (sa is None or M in ((1, 4, 5, 7, 9) if not peer else (1, 3, 4)) or (not peer and M in (2, 8)))
        order = (f"S..F{nf}X" if before and not (not peer and M in (2, 8)) else f"F{nf}X") + ("S" if sa is not None else "")
        if not peer and M in (2, 8): order = f"F{nf}?SX" if sb else order
        xw, ords = "n/a", []
        if sa is not None and ins[xi][1].split()[-2:] and kind.startswith("LD"):
            s = ctl(ins[xi][3])[0]
            xw = "none"
            for k2 in range(xi + 1, sa + 1):
                if s != 7 and ctl(ins[k2][3])[2] >> s & 1: xw = f"{ins[k2][1].split()[0]}@{ins[k2][0]:04x}"; break
        if sa is not None: ords = [ins[k2][1].split(" ")[-1] if ins[k2][1].startswith("@") else ins[k2][1].split()[0] for k2 in range(xi + 1, sa) if ORD.match(ins[k2][1])]
        print(f"{path.split('/')[-1]} {tag}: {order} X={ins[xi][1].split(',')[0]} xwait={xw} between={'+'.join(ords) or '-'}")
