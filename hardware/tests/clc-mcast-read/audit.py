#!/usr/bin/env python3
"""audit.py SASS...: for each probe<K,R,MODE> kernel of clc-mcast-read/test.cu in each cuobjdump SASS file, the request
(UGETNEXTWORKID) and the reader's first read of the slot (the first LDS.128 in address order): the nearest
SYNCS.PHASECHK before that read (none in the calibration, MODE 0, whose wait follows the read), the instructions
between them, and among those the ones that order memory (MEMBAR, FENCE, ERRBAR, CCTL). In MODE 1 (q) none is expected:
the read follows the wait loop's exit directly; in MODE 2 (ref) the proxy fence is MEMBAR.ALL.CTA; FENCE.VIEW.ASYNC.S."""
import re, sys
MODES = ["cal", "q", "ref"]
ORD = re.compile(r"^(@!?U?P\w+ )?(MEMBAR|FENCE|ERRBAR|CGAERRBAR|CCTL)")
for path in sys.argv[1:]:
    funcs, cur = {}, None
    for line in open(path):
        m = re.search(r"Function : (\S+)", line)
        if m: cur = funcs.setdefault(m.group(1), []); continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;", line)
        if m and cur is not None: cur.append((m.group(1), m.group(2)))
    for name, ins in funcs.items():
        m = re.match(r"_Z5probeILi(\d)ELi(\d)ELi(\d)E", name)
        if not m: continue
        K, R, M = map(int, m.groups()); tag = f"{MODES[M]}_k{K}_r{R}"
        req = [x[1].split()[-3] if x[1].startswith("@") else x[1].split()[0] for x in ins if "UGETNEXTWORKID" in x[1]]
        ld = next((k for k, x in enumerate(ins) if re.search(r"\bLDS\.128\b", x[1])), None)
        if ld is None: print(f"{path.split('/')[-1]} {tag}: NO LDS.128"); continue
        pc = next((k for k in range(ld - 1, -1, -1) if "SYNCS.PHASECHK" in ins[k][1]), None)
        if M == 0:
            spin = any("SR_CLOCKLO" in ins[k][1] for k in range(max(0, ld - 12), ld))
            print(f"{path.split('/')[-1]} {tag}: request={'+'.join(req) or 'none'} read={ins[ld][0]} spin_before_read={spin}")
            continue
        between = ins[pc + 1:ld] if pc is not None else []
        ords = [x[1] for x in between if ORD.match(x[1])]
        print(f"{path.split('/')[-1]} {tag}: request={'+'.join(req) or 'none'} wait={ins[pc][0] if pc is not None else 'none'} read={ins[ld][0]} "
              f"between={len(between)} ordering={';'.join(ords) or 'none'}")
