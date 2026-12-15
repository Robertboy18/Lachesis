#!/usr/bin/env python3
"""excerpts.py SASS...: per mode kernel, the epilogue's tail from its last LDTM to the hand-back arrive, and the leader's
EMPTY wait to its first paired MMA, each instruction with its write scoreboard (wr), read scoreboard (rd) and wait mask."""
import re, sys
sys.path.insert(0, __import__('os').path.dirname(__file__))
from audit import funcs, ctl, MODES
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        m = re.match(r"_Z4kernILi(\d)EE", name)
        if not m: continue
        mode = MODES[int(m.group(1))]
        arr = [a for a, x in enumerate(ins) if re.search(r"SYNCS\.ARRIVE\S*\.RED\.A1T0", x[1]) and any("LDTM" in y[1] for y in ins[:a])]
        mma = [a for a, x in enumerate(ins) if re.search(r"UTC\w*MMA\.2CTA", x[1])]
        print(f"===== {path.split('/')[-1]} kern<{m.group(1)}> ({mode})")
        for a in arr[-1:]:
            l = max(max(k for k in range(a) if "LDTM" in ins[k][1]), a - 40)
            print("  epilogue: last LDTM .. hand-back arrive")
            for k in range(l, a + 1):
                w, r, mk = ctl(ins[k][3]); print(f"    {ins[k][0]:04x}  wr={w} rd={r} wait={mk:06b}  {ins[k][1]}")
        if mma:
            a = mma[0]; p = max(k for k in range(a) if "SYNCS.PHASECHK" in ins[k][1])
            print("  leader: EMPTY wait .. first paired MMA")
            for k in range(p, a + 1):
                w, r, mk = ctl(ins[k][3]); print(f"    {ins[k][0]:04x}  wr={w} rd={r} wait={mk:06b}  {ins[k][1]}")
