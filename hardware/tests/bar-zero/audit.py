#!/usr/bin/env python3
"""audit.py SASS...: per kernel of test.cu, the barrier instructions ptxas emitted for each barrier-1 PTX line.

The kernels' template arguments name their barrier-1 lines (kq<A,B,R>: three; km<A,B,SP>: two, none for L_NONE; ko<A,B>:
two; kl<L,LONE>: one). Each line kind has one expected SASS form: a register count (`%c` lines) `BAR.SYNC… 0x1, Rn` or
`BAR.ARV 0x1, Rn`; an omitted count a bare `BAR.SYNC… 0x1`; a literal count `0x1, 0x40` (64) or `0x1, 0x60` (96). A
kernel is `ok` when the multiset of its non-fallback barrier-1 instructions is exactly the multiset its lines want: no
count folded into an immediate, no line merged, dropped or duplicated. A non-aligned `barrier.sync` also gets an
out-of-line copy for a diverged warp (`WARPSYNC.COLLECTIVE` ... `BAR.SYNC Rx, Rx` ... `ENDCOLLECTIVE`, id and count packed
in Rx); those are listed as `fallback` and counted apart. The last line counts kernels not `ok`."""
import re, sys
from collections import Counter
KIND = ['R', 'O', 'E', 'RB', 'OB', 'EB', 'AR', 'E96B', 'NONE']
WANT = {'R': 'sync reg', 'RB': 'sync reg', 'AR': 'arv reg', 'O': 'sync bare', 'OB': 'sync bare', 'E': 'sync 0x40',
        'EB': 'sync 0x40', 'E96B': 'sync 0x60'}
def form(ins):
    m = re.search(r'BAR\.(SYNC|ARV)\S* 0x1(?:, (\S+))?$', ins)
    if not m:
        return None
    op = m.group(1).lower()
    c = m.group(2)
    return f"{op} {'bare' if c is None else 'reg' if c.startswith('R') else c}"
bad = 0
for fn in sys.argv[1:]:
    cur, bars = None, {}
    for line in open(fn, errors='replace'):
        m = re.search(r'Function : (\S+)', line)
        if m:
            cur = m.group(1); bars[cur] = []; continue
        m = re.search(r'/\*[0-9a-f]{4,}\*/\s+(.*?)\s*;', line)
        if cur and m and re.search(r'\bBAR\.(SYNC|ARV|RED)', m.group(1)):
            bars[cur].append(re.sub(r'\s+', ' ', m.group(1)).strip())
    for f, bs in sorted(bars.items()):
        mq = re.match(r'_Z2kqILi(\d+)ELi(\d+)ELi(\d+)EEv1P', f)
        mm = re.match(r'_Z2kmILi(\d+)ELi(\d+)ELi(\d+)EEv1P', f)
        mo = re.match(r'_Z2koILi(\d+)ELi(\d+)EEv1P', f)
        ml = re.match(r'_Z2klILi(\d+)ELi(\d+)EEv1P', f)
        if mq:
            lines = [KIND[int(x)] for x in mq.groups()]; name = f"kq<{','.join(lines)}>"
        elif mm:
            a, b, sp = mm.groups(); lines = [KIND[int(a)], KIND[int(b)]]; name = f"km<{','.join(lines)}>{'_s' if sp == '1' else '_g'}"
        elif mo:
            lines = [KIND[int(x)] for x in mo.groups()]; name = f"ko<{','.join(lines)}>"
        elif ml:
            lines = [KIND[int(ml.group(1))]]; name = f"kl<{lines[0]}{',lone' if ml.group(2) == '1' else ''}>"
        else:
            continue
        want = Counter(WANT[k] for k in lines if k != 'NONE')
        got = Counter(x for x in (form(re.sub(r'^@!?U?P\d+ ', '', b)) for b in bs) if x)
        fb = sum(1 for b in bs if re.search(r'BAR\.\S+ (R\d+), \1$', b))
        ok = got == want
        bad += not ok
        print(f"{fn.rsplit('/', 1)[-1]} {name} want={dict(want)} got={dict(got)} {'ok' if ok else 'MISMATCH'} fallback={fb} :: {' | '.join(bs)}")
print(f"kernels not ok: {bad}")
