# Usage: python3 classify.py [sass-dir]; decodes with ../ptxas-sm100a/sass.py.
import sys, glob, os, re
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'ptxas-sm100a'))
import sass
sass_dir = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, 'sass')
rows = {0:'relaxed test_wait', 1:'relaxed + fence.acquire.cta', 2:'relaxed + fence.acq_rel.cta', 3:'default (.acquire.cta) test_wait',
        4:'default try_wait', 5:'relaxed + fence.acquire.cluster', 6:'relaxed + fence.sc.cta', 7:'relaxed + fence.acquire.gpu',
        8:'relaxed try_wait', 9:'test_wait.acquire.cluster', 10:'default + fence.acq_rel.cta', 11:'default + fence.sc.cta'}
res = {}
for p in sorted(glob.glob(os.path.join(sass_dir, '*.sass'))):
    m = re.match(r'p-(\d+\.\d+)-(\w+)-(\d+)\.sass', os.path.basename(p))
    v, a, r = m.group(1), m.group(2), int(m.group(3))
    f = sass.parse(p)
    ins = list(f.values())[0]
    # probe: first PHASECHK after the ARRIVE
    ia = [i for i, x in enumerate(ins) if 'SYNCS.ARRIVE' in x[1]][0]
    ip = [i for i, x in enumerate(ins) if i > ia and 'PHASECHK' in x[1]][0]
    ic = [i for i, x in enumerate(ins) if i > ip and 'UBLKCP' in x[1]][0]
    wb = ins[ip][2][2]
    ops = []
    co = None
    for x in ins[ip:ic + 1]:
        t = x[1]; w = x[2][4]
        name = t.split()[0] if not t.startswith('@') else t.split()[1]
        if x is not ins[ip] and (w == 63 or (wb != 7 and (w >> wb) & 1)):
            co = co or f'{name} waits ' + ('all' if w == 63 else f'sb{wb}')
        if any(k in t for k in ('MEMBAR', 'FENCE', 'CCTL', 'ERRBAR', 'NANOSLEEP', 'PHASECHK')) or w == 63:
            ops.append(name + ('(all)' if w == 63 else ''))
    res[(v, a, r)] = (('CO: ' + co) if co else 'HW', ' '.join(ops))
vers = sorted({k[0] for k in res}, key=lambda s: tuple(map(int, s.split('.'))))
for a in ('103a', '100a', '90a'):
    print(f'== sm_{a}')
    for r in rows:
        line = [f'{r:2d} {rows[r]:34s}']
        for v in vers:
            k = (v, a, r)
            if k in res: line.append(f'{v}: {res[k][0]} [{res[k][1]}]')
        print(' | '.join(line))
