# Run relcheck on every dump directory listed (one per line) and assert result.txt and worst.txt equal the recorded ones.
# usage: python3 -I relrun.py <threads> <list> <recorded root or -> ; logs seconds per directory. relcheck is the checker
# built from check.cpp with relcheck.patch, beside this script.
import math, re, subprocess, sys, time
from pathlib import Path

def kv(p): return dict(x.split('=', 1) for x in p.read_text().splitlines() if '=' in x)

threads, lst, rec = sys.argv[1], Path(sys.argv[2]), sys.argv[3]
here = Path(__file__).resolve().parent
for name in lst.read_text().split():
    d = Path(name)
    m = kv(d / 'meta.txt')
    pairs = int(m['sq']) * int(m['nh']) * int(m['nb']) * int(m['sk'])
    cap = max(180, 3 * math.ceil(5 + 10 * pairs / 1e9))
    t = time.monotonic()
    with (d / 'relcheck.out').open('w') as f:
        r = subprocess.run(['timeout', str(cap), str(here / 'relcheck'), str(d), threads], stdout=f, stderr=subprocess.STDOUT)
    s = time.monotonic() - t
    if r.returncode:
        print(name, 'exit', r.returncode, (d / 'relcheck.out').read_text()[-2000:], flush=True)
        sys.exit(r.returncode)
    if rec != '-':
        # rows tied at the largest ratio (zeroq: every row equal) are named by thread timing, so the row index is ignored
        for fn in ('result.txt', 'worst.txt'):
            a, b = ((x / fn).read_text() for x in (d, Path(rec) / d.name))
            a, b = (sorted(re.sub(r'(,i| i=)[0-9]+', '', t).splitlines()) for t in (a, b))
            assert a == b, (name, fn)
    print('%s seconds=%.2f %s' % (name, s, (d / 'rel.txt').read_text().splitlines()[3].split(' worst_rel=')[0]), flush=True)
print('DONE', time.strftime('%FT%TZ', time.gmtime()), flush=True)
