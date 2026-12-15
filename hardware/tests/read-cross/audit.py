#!/usr/bin/env python3
"""audit.py SASS...: for each probe kernel of read-cross/test.cu (probe<0> c70, <1> q, <2> cal, <3> ref) in each cuobjdump
SASS file, the main path up to its first EXIT (the warp-divergent fallback copies after it are left out) as a sequence
of the instructions that decide the order: STS (the writers' generic stores), FENCE.VIEW.ASYNC.S (c70's proxy fence),
BAR.SYNC, UTMASTG (tensor stores) or UBLKCP (plain bulk stores, test-b.cu), counted, UTMACMDFLUSH (commit_group), DEPBAR (the group waits) and the clock reads
around the wait. `ok` when warp 0's BAR.SYNC 0x1 after the copies is preceded by DEPBAR.LE SB0 with the row's count
(1 for c70, q and cal; 0 for ref) and nothing else waits on SB0 between the last UTMACMDFLUSH and that BAR.SYNC: the
issuer's half is then the compiled wait, and what the wait waits for is the machine's."""
import re, sys
WANT = {"0": ("c70", "0x1"), "1": ("q", "0x1"), "2": ("cal", "0x1"), "3": ("ref", "0x0")}
for path in sys.argv[1:]:
    funcs, cur = {}, None
    for line in open(path):
        m = re.search(r"Function : (\S+)", line)
        if m: cur = funcs.setdefault(m.group(1), []); continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;", line)
        if m and cur is not None: cur.append((m.group(1), m.group(2)))
    for name, ins in sorted(funcs.items()):
        m = re.match(r"_Z5probeILi(\d)EEv", name)
        if not m: continue
        tag, n = WANT[m.group(1)]
        seq, last = [], None
        for a, x in ins:
            op = x.split()[0] if not x.startswith("@") else x.split()[1]
            key = next((k for k in ("STS", "FENCE.VIEW.ASYNC.S", "BAR.SYNC", "UTMASTG", "UBLKCP", "UTMACMDFLUSH", "DEPBAR", "CS2R") if op.startswith(k)), None)
            if key == "CS2R" and "SR_CLOCK" not in x: key = None
            if key:
                item = x if key in ("DEPBAR", "BAR.SYNC") else key
                if seq and seq[-1][0] == item: seq[-1][1] += 1
                else: seq.append([item, 1])
            if op == "EXIT" and not x.startswith("@"): break
        flat = [s for s, _ in seq]
        bars = [i for i, s in enumerate(flat) if s.startswith("BAR.SYNC")]
        flushes = [i for i, s in enumerate(flat) if s == "UTMACMDFLUSH"]
        ok = False
        if len(bars) >= 2 and flushes:
            lf = max(i for i in flushes if i < bars[1]) if any(i < bars[1] for i in flushes) else None
            deps = [flat[i] for i in range(lf + 1, bars[1]) if flat[i].startswith("DEPBAR")] if lf is not None else []
            ok = deps == [f"DEPBAR.LE SB0, {n}"]
        print(f"{path.split('/')[-1]} {tag}: {'ok' if ok else 'CHECK'}: " + "; ".join(f"{s}" + (f" x{c}" if c > 1 else "") for s, c in seq))
