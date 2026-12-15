# Independent recheck of single O words: attnO and A to 60 significant digits from the dumps, with Python's decimal module,
# sharing no code with check.cpp. usage: python3 -I relexact.py <dump dir> <b> <h> <i> <e>   (dump dir holds q/k/v/o and meta)
import struct, sys
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path
import numpy as np

getcontext().prec = 60
d, b, h, i, e = Path(sys.argv[1]), *map(int, sys.argv[2:6])
meta = dict(x.split('=', 1) for x in (d / 'meta.txt').read_text().splitlines() if '=' in x)
sq, sk, nh = int(meta['sq']), int(meta['sk']), int(meta['nh'])
c = Fraction(struct.unpack('<f', struct.pack('<I', int(meta['scale_bits'], 16)))[0])

def f16(a): return a.view(np.float16).astype(np.float64)  # exact: every .f16 is a double
def rows(name, n, row0, count):
    a = np.fromfile(d / name, dtype=np.uint16, count=count * 128, offset=2 * (((b * nh + h) * n + row0) * 128))
    return f16(a).reshape(count, 128)

q = rows('q.u16', sq, i, 1)[0]
K, V = rows('k.u16', sk, 0, sk), rows('v.u16', sk, 0, sk)
o = rows('o.u16', sq, i, 1)[0][e]
# exact scores: integers of 2^-48
qu = [int(Fraction(x) * 2**24) for x in q]
Ku = (K * 2**24).astype(object)
s = [sum(qu[k] * int(Ku[j, k]) for k in range(128)) for j in range(sk)]
t = [c * Fraction(z, 2**48) for z in s]
T = max(t)
ln2 = Decimal(2).ln()
w = [((Decimal(x.numerator) / Decimal(x.denominator)) * ln2).exp() for x in (tj - T for tj in t)]
S = sum(w)
N = sum(wj * Decimal(Fraction(V[j, e]).numerator) / Decimal(Fraction(V[j, e]).denominator) for j, wj in enumerate(w))
X = sum(wj * abs(Decimal(Fraction(V[j, e]).numerator) / Decimal(Fraction(V[j, e]).denominator)) for j, wj in enumerate(w))
attn, A = N / S, X / S
O = Decimal(Fraction(o).numerator) / Decimal(Fraction(o).denominator)
print('dir', d.name, 'b', b, 'h', h, 'i', i, 'e', e, 'sk', sk)
print('attnO', '%.15e' % attn, 'O', '%.15e' % O, 'A', '%.12e' % A, 'M', '%.12g' % np.abs(V[:, e]).max())
print('rel', '%.12e' % (abs(O - attn) / abs(attn)), 'A/|attnO|', '%.6g' % (A / abs(attn)))
