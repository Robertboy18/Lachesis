#!/usr/bin/env python3
"""audit.py SASS...: per kernel of test.cu, how cp.async.mbarrier.arrive was lowered: the increment
(SYNCS.ARRIVE.TRANS64.RED.A0T1, a +1 on the tx-count), the arrive-on when the copies land
(ARRIVES.LDGSTSBAR.64.TRANSCNT; .noinc: ARRIVES.LDGSTSBAR.64.ARVCNT), the LDGSTS copies, and whether the pair sits in
a loop (a backward branch after it: one pair per iteration, not merged). `ok` when every kernel has A0T1 and TRANSCNT
inside its issuer loop."""
import re, sys
bad = 0
for fn in sys.argv[1:]:
    cur, ins = None, {}
    for line in open(fn, errors='replace'):
        m = re.search(r'Function : (\S+)', line)
        if m:
            cur = m.group(1); ins[cur] = []; continue
        m = re.match(r'\s*/\*([0-9a-f]+)\*/\s+(.*?);', line)
        if cur and m:
            ins[cur].append((int(m.group(1), 16), re.sub(r'\s+', ' ', m.group(2)).strip()))
    for f, xs in sorted(ins.items()):
        m = re.match(r'_Z4kincILi(\d+)ELi(\d+)ELi(\d+)ELi(\d+)ELi(\d+)EEv1P', f)
        if not m:
            continue
        a0t1 = [a for a, s in xs if 'SYNCS.ARRIVE.TRANS64.RED.A0T1' in s]
        tc = [a for a, s in xs if 'ARRIVES.LDGSTSBAR.64.TRANSCNT' in s]
        ac = [a for a, s in xs if 'ARRIVES.LDGSTSBAR.64.ARVCNT' in s]
        ld = [a for a, s in xs if s.split(' ')[0].lstrip('@!P0123456789 ').startswith('LDGSTS') or ' LDGSTS' in ' ' + s]
        # a backward branch located after the first A0T1 and targeting at or before the first LDGSTS
        loop = False
        if a0t1 and ld:
            for a, s in xs:
                mm = re.search(r'BRA(?:\.\w+)*\s+(?:!?U?P\d+,\s*)?0x([0-9a-f]+)', s)
                if mm and a > a0t1[0] and int(mm.group(1), 16) <= min(ld):
                    loop = True; break
        ok = bool(a0t1) and bool(tc) and loop
        bad += not ok
        print(f"{fn} kinc<S={m.group(1)},WHO={m.group(2)},ISSW={m.group(3)},CL={m.group(4)},MD={m.group(5)}> "
              f"A0T1={len(a0t1)} TRANSCNT={len(tc)} ARVCNT={len(ac)} LDGSTS={len(ld)} loop={'yes' if loop else 'no'} "
              f"{'ok' if ok else 'CHECK'}")
print(f"kernels to check: {bad}")
