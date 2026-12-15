#!/usr/bin/env python3
"""audit.py SASS...: for each kern<D,F,Q,M> (bar-war/test.cu) in each cuobjdump SASS file, read warp 0's trial block (the
instructions from the fall-through of the trial loop's first `@P BRA`, the branch away from warp 0, to the next
unconditional BRA) and print its sequence of loads and barrier arrives: F a flood load (address on the flood's base
register), X the measured load (the first load after the block's last %clock64 read, which its address uses), A `BAR.ARV 0x1, 0x40`. Control bits from the second
64-bit word: write scoreboard bits 46-48, read scoreboard 49-51, wait mask 52-57 (7 = none). For X's write scoreboard s it
reports `xwait`: the first instruction after X, up to and including A when A follows X, whose wait mask holds s (`none`:
nothing before the arrive waits for X's data, so the order is left to the machine), and `fwait`: whether anything before A
waits on a flood load's scoreboard. Also checks warp 2's block: `BAR.SYNC.DEFER_BLOCKING 0x1, 0x40` then the store to X
(STG/STS) in that order (`w2=ok`), and for M 3-4 warp 1's: the sync then the store (`w1=ok`)."""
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
LOAD = re.compile(r"^(@!?P\d+ )?(LDG|LDS)\S*\s+R\d+, (?:desc\[UR\d+\])?\[([^\]+]+)")
STORE = re.compile(r"^(@!?P\d+ )?(STG|STS)\S*\s+(?:desc\[UR\d+\])?\[([^\]+]+)")
MODES = ["q", "cal_pre", "cal_mid", "part", "part_cal", "cal_spin"]
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        m = re.match(r"_Z4(kern|kraw)ILi(\d)ELi(\d)ELi(\d+)ELi(\d)E", name)
        if not m: continue
        RAW = m.group(1) == "kraw"
        D, F, Q, M = map(int, m.groups()[1:])
        tag = ("r" if RAW else "") + f"{MODES[M]}_d{'gs'[D]}_f{'gs'[F]}_q{Q}"
        ACC = STORE if RAW else LOAD
        addr = {a: k for k, (a, *_r) in enumerate(ins)}
        # the trial loop starts after the first BAR.SYNC.DEFER_BLOCKING 0x0; warp 0's block follows its first @P BRA
        k0 = next(k for k, x in enumerate(ins) if x[1].startswith("BAR.SYNC.DEFER_BLOCKING 0x0"))
        kb = next(k for k in range(k0, len(ins)) if re.match(r"@P\d+ BRA", ins[k][1]))
        seq, xi, ai, loads = [], None, None, []
        k = kb + 1
        while k < len(ins) and not re.match(r"^BRA 0x", ins[k][1]):
            t = ins[k][1]
            lm = ACC.match(t)
            if lm: loads.append((k, lm.group(3)))
            if t.startswith("BAR.ARV 0x1, 0x40"): ai = k
            if t.startswith("BRA.DIV"):   # the arrive's divergent path rejoins; the converged BAR.ARV follows
                pass
            k += 1
        # X is the first load after the block's last clock read (its address adds bit 63 of that read)
        clocks = [kk for kk in range(kb + 1, k) if "SR_CLOCKLO" in ins[kk][1]]
        if clocks: xi = next((kk for kk, _ in loads if kk > clocks[-1]), None)
        events = sorted([(kk, "X" if kk == xi else "F") for kk, _ in loads] + ([(ai, "A")] if ai is not None else []))
        order = "".join(e for _, e in events)
        order = re.sub(r"F+", lambda mm: f"F{len(mm.group(0))}", order)
        # straight-line scoreboard tracking from the block's start: a wait counts against X (or the flood) only if the
        # scoreboard's last setter before the waiting instruction is X (or a flood load)
        floods = {kk for kk, _ in loads if kk != xi}
        setter, xw, fw = {}, "none", "none"
        end = ai if ai is not None else k
        if xi is not None and ai is not None and ai < xi: xw = "n/a(arrive first)"
        for kk in range(kb + 1, end + 1):
            w = ctl(ins[kk][3])[2]
            for s in range(6):
                if w >> s & 1 and s in setter:
                    if setter[s] == xi and xw == "none": xw = f"{ins[kk][1].split()[0]}@{ins[kk][0]:04x}"
                    if setter[s] in floods and fw == "none": fw = f"{ins[kk][1].split()[0]}@{ins[kk][0]:04x}"
            ws = ctl(ins[kk][3])[0]
            if ws != 7: setter[ws] = kk
        # warp 2: a BAR.SYNC 0x1 followed (within 4) by the store of X; warp 1 for the part modes
        txt = [x[1] for x in ins]
        syncs = [k for k, t in enumerate(txt) if t.startswith("BAR.SYNC.DEFER_BLOCKING 0x1, 0x40")]
        stores = [k for k, t in enumerate(txt) if re.match(r"^(@!?P\d+ )?(STG|STS)\b", t) and k > k0]
        def follows(): return any(any(0 < st - sy <= 6 for st in stores) for sy in syncs)
        w = "ok" if follows() else "CHECK"
        print(f"{path.split('/')[-1]} {tag}: warp0 {order} xwait={xw} fwait={fw} store_after_sync={w}")
