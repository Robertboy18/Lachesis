#!/usr/bin/env python3
"""T1541: per row, the instructions that matter, in address order, from a cuobjdump -sass file: the request
(UGETNEXTWORKID), mbarrier waits and arrives (SYNCS), membars, CTA barriers, shared loads and stores, branches and clock
reads. Usage: audit.py test.sass"""
import re, sys
ROWS = ["q_flag", "q_bar", "q_mbar", "q_self", "c_nowait", "c_early", "c_bar", "c_delay", "c_mbar"]
ROWS2 = ["x_flag", "x_bar", "x_nowait", "x_barnw", "x_delay"]
KEY = re.compile(r"UGETNEXTWORKID|SYNCS|MEMBAR|BAR\.SYNC|BAR\.ARV|UCGABAR|CGAERRBAR|LDS|STS|LD\.|ST\.|BRA|CS2R|FENCE|CCTL|WARPSYNC|ELECT|EXIT|NANOSLEEP")
fn, out = None, {}
for line in open(sys.argv[1]):
    m = re.search(r"Function : _Z5probeILi(\d+)EE", line)
    m2 = re.search(r"Function : _Z6probe2ILi(\d+)EE", line)
    if m or m2:
        fn = ROWS[int(m.group(1))] if m else ROWS2[int(m2.group(1))]
        out[fn] = []
        continue
    m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;", line)
    if fn and m and KEY.search(m.group(2)):
        out[fn].append(f"{m.group(1)} {m.group(2)}")
for r in ROWS + ROWS2:
    if r in out:
        print(f"== {r}")
        for s in out[r]:
            print("   ", s)
