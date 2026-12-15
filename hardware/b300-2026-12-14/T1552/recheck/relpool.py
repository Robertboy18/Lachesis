# Pool relcheck's per-word relative errors over the dump directories listed (one per line).
# usage: python3 -I relpool.py <list>    prints the distribution per |attnO| class, the worst words and the rounded fraction
# Percentiles use check.cpp's convention: the k-th smallest, k = ceil(p n) (the smallest value with a fraction p at or below it).
import math, sys
from pathlib import Path
import numpy as np

def kv(p): return dict(x.split('=', 1) for x in p.read_text().splitlines() if '=' in x and ' ' not in x.split('=', 1)[0])

def classes(p):
    out = {}
    for line in p.read_text().splitlines()[3:]:
        name, *fields = line.split(' ')
        out[name] = {k: v for k, v in (f.split('=', 1) for f in fields)}
    return out

def pct(v, p):
    if v.size == 0: return float('nan')
    k = min(v.size - 1, math.ceil(p * v.size) - 1) if p > 0 else 0
    return float(np.partition(v, k)[k])

dirs = [Path(x) for x in Path(sys.argv[1]).read_text().split()]
rels, clss = [], []
checked = rounded_eq = rounded_und = rounded_pt = 0
worst = {}  # class -> (rel, dir, fields)
bounds = {}  # class -> [max lo, max hi, n, undetermined]
famworst = {}
for d in dirs:
    r = np.fromfile(d / 'rel.f32', dtype=np.float32)
    c = np.fromfile(d / 'cls.u8', dtype=np.uint8)
    res, rt = kv(d / 'result.txt'), kv(d / 'rel.txt')
    assert r.size == c.size == int(res['o_checked']) == int(rt['checked']), d
    rels.append(r), clss.append(c)
    fam = d.name.split('-')[0]
    checked += int(rt['checked']); rounded_eq += int(rt['rounded_eq']); rounded_und += int(rt['rounded_undecided'])
    rounded_pt += int(res['o_rounded'])
    for name, f in classes(d / 'rel.txt').items():
        b = bounds.setdefault(name, [0.0, 0.0, 0, 0, 0])
        b[0] = max(b[0], float(f['max_lo'])); b[1] = max(b[1], float(f['max_hi'])); b[2] += int(f['n']); b[3] += int(f['undetermined']); b[4] += int(f['edge'])
        if int(f['n']) and float(f['worst_rel']) > worst.get(name, (-1,))[0]: worst[name] = (float(f['worst_rel']), d.name, f)
        key = (fam, name)
        if int(f['n']) and float(f['worst_rel']) > famworst.get(key, (-1,))[0]: famworst[key] = (float(f['worst_rel']), d.name, f)

famnames = [d.name.split('-')[0] for d in dirs]
famidx = {f: i for i, f in enumerate(dict.fromkeys(famnames))}
fams = [np.full(r.size, famidx[f], dtype=np.uint8) for r, f in zip(rels, famnames)]
rel, cls, fam = np.concatenate(rels), np.concatenate(clss), np.concatenate(fams)
del rels, clss, fams
print('configurations', len(dirs), 'O words', rel.size, 'checked', checked)
cl, big = cls & 3, (cls & 4) != 0
sel = {'all': np.ones(rel.size, bool), 'normal': cl == 0, 'subnormal': cl == 1, 'below': cl == 2, 'zero': cl == 3, 'big': big, 'calm': (cls & 32) != 0, 'normal&calm': (cl == 0) & ((cls & 32) != 0)}
print('| class | words | fraction | max | p99.99 | p99 | p50 | rigorous max in |')
print('|---|---:|---:|---:|---:|---:|---:|---|')
for name, m in sel.items():
    v = rel[m]
    b = bounds.get(name)
    rig = '[%.6g, %.6g]' % (b[0], b[1]) if b else ''
    print('| %s | %d | %.3g | %.6g | %.4g | %.4g | %.4g | %s |' % (name, v.size, v.size / rel.size, v.max() if v.size else float('nan'), pct(v, 0.9999), pct(v, 0.99), pct(v, 0.5), rig))
for name, b in bounds.items(): print('class', name, 'n', b[2], 'undetermined (|ref| <= refT)', b[3], 'on a class edge (class rests on the reference error)', b[4])
print('\nworst word per class (relcheck rel.txt fields; cancellation = A/|attnO|):')
for name, (w, dn, f) in worst.items():
    print(name, dn, ' '.join('%s=%s' % kv_ for kv_ in f.items()), 'A/|attnO|=%.4g' % (float(f['A']) / abs(float(f['ref'])) if float(f['ref']) else float('inf')), 'M/|attnO|=%.4g' % (float(f['M']) / abs(float(f['ref'])) if float(f['ref']) else float('inf')))
print('\nper family; normal: |attnO| >= 2^-14, big: |attnO| >= M/100, calm: A <= 2|attnO| (little cancellation): max, p99.99, p99, p50; worst word')
inv = {i: f for f, i in famidx.items()}
for i in range(len(famidx)):
    for name in ('normal', 'big', 'calm'):
        v = rel[(fam == i) & sel[name]]
        w = famworst.get((inv[i], name))
        ws = '%s b%s h%s i%s e%s ref=%s got=%s A=%s M=%s kappa=%s' % (w[1], *(w[2][k] for k in ('b', 'h', 'i', 'e', 'ref', 'got', 'A', 'M', 'kappa'))) if w else ''
        print('%s %s n=%d max=%.4g p99.99=%.4g p99=%.4g p50=%.4g | %s' % (inv[i], name, v.size, v.max() if v.size else float('nan'), pct(v, 0.9999), pct(v, 0.99), pct(v, 0.5), ws))
print('\ncorrectly rounded (O == attnO rounded to .f16, decided with the reference error):', rounded_eq, '/', checked, '= %.6f' % (rounded_eq / checked),
      '; undecided', rounded_und, '; float64 point estimate (check.cpp o_rounded)', rounded_pt, '= %.6f' % (rounded_pt / checked))
ok = (cls & 8) != 0
for name in ('normal', 'subnormal', 'below', 'zero'):
    m = sel[name]
    print('  rounded fraction among', name, '%.6f' % (ok[m].mean() if m.any() else float('nan')))
