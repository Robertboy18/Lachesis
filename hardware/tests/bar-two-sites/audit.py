#!/usr/bin/env python3
"""audit.py SASS...: per kernel of test.cu, the barrier instructions ptxas kept on the round's lines.

Prints one line per kernel and file: the row's shape, the barrier instructions after the kernel's first (the
__syncthreads before the loop), and `two` when the count matches the PTX lines of the shape (2 for a two-line shape,
8 for arrive (two lines per barrier, four barriers), 4 for counted, 1 for onesite, 0 for nobar), `MERGED` when fewer (ptxas merged lines), `MORE` when more."""
import re, sys
SHAPES = ['onesite', 'diamond', 'far', 'call', 'guarded', 'guardedx', 'spell', 'spellna', 'arrive', 'counted', 'popc',
          'cal_popcneg', 'cal_nobar', 'cal_late']
LINES = {'onesite': 1, 'arrive': 8, 'counted': 4, 'cal_nobar': 0}
SPLIT = {0: '', 1: '_one', 2: '_lanes'}
bad = 0
for fn in sys.argv[1:]:
    cur, bars = None, {}
    for line in open(fn, errors='replace'):
        m = re.search(r'Function : (\S+)', line)
        if m:
            cur = m.group(1); bars[cur] = []; continue
        if cur and re.search(r'\bBAR\.(SYNC|ARV|RED)', line):
            ins = re.sub(r'/\*[0-9a-f]+\*/', '', line).strip().rstrip(';').strip()
            bars[cur].append(re.sub(r'\s+', ' ', ins.split(';')[0]))
    for f, bs in sorted(bars.items()):
        m = re.match(r'_Z4kbarILi(\d+)ELi(\d+)ELi(\d+)ELi(\d+)EEv1P', f)
        if not m:
            continue
        v, w, split, sp = map(int, m.groups())
        shape = SHAPES[v]
        name = f"{shape}_w{w}{SPLIT[split]}_{'s' if sp else 'g'}"
        want = LINES.get(shape, 2)
        got = bs[1:]
        verdict = 'two' if len(got) == want else ('MERGED' if len(got) < want else 'MORE')
        if verdict != 'two':
            bad += 1
        print(f"{fn} {name} lines={want} sass={len(got)} {verdict} :: {' | '.join(got)}")
print(f"kernels not keeping their lines: {bad}")
