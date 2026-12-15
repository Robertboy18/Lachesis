"""relay-scope (T1482) SASS audit: audit.py <test.sass>.

1. Each question row against its calibration (FENCED 1 against 0, all else equal): the memory and ordering opcodes of
   the two kernels, diffed; prints each distinct difference with the number of pairs showing it.
2. Each fenced, unflooded, acquiring row: its RMW, red, strong load and invalidate opcodes in program order (X's red,
   O's relay, Q's poll and reread)."""
import collections, re, subprocess, sys, difflib

txt = open(sys.argv[1]).read().split('\n')
funcs, cur = collections.OrderedDict(), None
for l in txt:
    m = re.search(r'Function : (\S+)', l)
    if m: cur = m.group(1); funcs[cur] = []; continue
    if cur:
        m = re.match(r'\s*/\*([0-9a-f]{4})\*/\s+(.*?);', l)
        if m: funcs[cur].append(re.sub(r'^@!?U?P\w+\s+', '', m.group(2)).split()[0])
names = list(funcs)
dem = subprocess.run(['/usr/local/cuda-13.3/bin/cu++filt'], input='\n'.join(names), capture_output=True, text=True).stdout.split('\n')
args = {}
for n, d in zip(names, dem):
    m = re.search(r'probe<(.*?)>\(', d)
    if m: args[tuple(int(x.split(')')[-1]) for x in m.group(1).split(', '))] = n  # OP PL WS DS FENCED QRLX FL
mem = re.compile(r'^(MEMBAR|FENCE|CCTL|ATOM|RED|STG|STS|ST\b|ST\.|LDG|LDS|LD\b|LD\.|SYNCS|ERRBAR|CGAERRBAR)')
ops = lambda n: [o for o in funcs[n] if mem.match(o)]
segs, tot = collections.Counter(), 0
for a, n in args.items():
    if a[4] == 1 and a[5] == 0 and a[:4] + (0,) + a[5:] in args:
        tot += 1
        x, y = ops(n), ops(args[a[:4] + (0,) + a[5:]])
        sm = difflib.SequenceMatcher(a=y, b=x, autojunk=False)
        segs[tuple((t, ' '.join(y[i1:i2]), ' '.join(x[j1:j2])) for t, i1, i2, j1, j2 in sm.get_opcodes() if t != 'equal')] += 1
print('1. question rows against their calibrations:', tot, 'pairs')
for d, c in segs.items(): print('  ', c, 'pairs, calibration -> question:', d)
OPS = ['cas', 'add', 'exch', 'red', 'wide', 'ends', 'clu']; PLS = ['p3', 'pw', 'pr', 'po']
keep = re.compile(r'^(ATOM|RED|LDG\.E\.STRONG|LD\.E\.STRONG|CCTL|ST\.E\.STRONG|STG\.E\.STRONG|SYNCS)')
print('2. fenced rows (FL 0): RMW, red, strong load and invalidate opcodes in order')
for a, n in sorted(args.items()):
    if a[4] == 1 and a[5] == 0 and a[6] == 0:
        print('  %s_%s_%s%s' % (OPS[a[0]], PLS[a[1]], 'ws' if a[2] else 'wg', 'ds' if a[3] else 'dg'), ' '.join(o for o in funcs[n] if keep.match(o)))
