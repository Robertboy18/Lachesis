#!/usr/bin/env python3
"""T1543: per kernel, the instructions that matter, in address order, from a cuobjdump -sass file: stores and loads
(STG, STS, LDG, LDS, LDGSTS), cp.async waits (LDGDEPBAR, DEPBAR), the meet (WARPSYNC, BRA.DIV), reconvergence (BSSY,
BSYNC), membars, mbarrier arrives and waits (SYNCS), CTA barriers, sleeps. Kernel bw<PL, FL, REL, CAL, CW>: PL g s a,
FL sf gf mb, REL 1 release (q) or 0 relaxed (x), CAL none pre solo nowait, CW the consumer warp (4: _same).
Usage: audit.py test.sass"""
import re, sys
PL, FL, CAL = "gsa", ["sf", "gf", "mb"], ["", "_pre", "_solo", "_nowait"]
KEY = re.compile(r"\b(STG|STS|LDG|LDS|LDGSTS|LDGDEPBAR|DEPBAR|WARPSYNC|BRA\.DIV|BSSY|BSYNC|MEMBAR|SYNCS|BAR\.SYNC|NANOSLEEP|EXIT)")
fn, out = None, {}
for line in open(sys.argv[1]):
    m = re.search(r"Function : _Z2bwILi(\d)ELi(\d)ELi(\d)ELi(\d)ELi(\d)EE", line)
    if m:
        pl, fl, rel, cal, cw = (int(x) for x in m.groups())
        fn = ("cal" if cal else "q" if rel else "x") + f"_{PL[pl]}_{FL[fl]}{CAL[cal]}" + ("_same" if cw == 4 else "")
        out[fn] = []
        continue
    m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;", line)
    if fn and m and KEY.search(m.group(2)):
        out[fn].append(f"{m.group(1)} {m.group(2)}")
for r in sorted(out):
    print(f"== {r}")
    for s in out[r]:
        print("   ", s)
