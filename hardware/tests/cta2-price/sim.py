"""A PTX-level protocol simulator for probe.ptx.in's instruction subset, run before any GPU time to find hangs.
Usage: python3 -I -B sim.py PREPROCESSED.ptx f|g SEED [NQ HEADS | TILES]   (f: SHAPE 1, by default nq 2 and one head, two
tiles; g: SHAPE 2, by default four tiles)

One two-CTA cluster runs and try_cancel hands it the other clusters' tiles one by one, then "not canceled". Every thread
is simulated per lane; mbarriers keep their phase, pending count and transaction count (PTX's phase completion, a
try_wait.parity P true once the phase of parity P has completed); copies' complete_tx, commits' multicast arrives and
try_cancel's response with its complete_tx are events after random delays; elect.sync, bar.warp.sync and the .sync.aligned
tcgen05 operations wait for the warp's 32 lanes, bar.sync for its count, barrier.cluster for both CTAs. MMAs, fences and
Tensor Memory loads do nothing. It reports `done` (then the harness's checks on the out rows and logs: coverage, every
role's responses, fills, tiles drained and issued, rank 0's FULL[0] address as each producer formed it) or `deadlock`
(every thread blocked with no event pending: the blocked threads by warp and label), and mbarrier misuse it saw. It
checks the protocol as written in PTX, not ptxas's code or the hardware's timing.
"""
import heapq, itertools, random, re, sys
from collections import defaultdict

M32 = 0xffffffff
SH = 0x400            # mov.u32 b, smem
CL = 0x10000000       # shared::cluster window of CTA k: CL * (k + 1) + offset
GEN = 0x7f0000000000  # generic shared window
OUT, LOG, DST = 0x100000000, 0x200000000, 0x300000000


def parse(text):
    body = text[text.index('{', text.index('.entry')):]
    ins, labels = [], {}
    for raw in body.split(';'):
        raw = raw.strip()
        while True:
            m = re.match(r'^([A-Za-z_]\w*):(?!:)\s*', raw)
            if not m:
                break
            labels[m.group(1)] = len(ins)
            raw = raw[m.end():]
        if not raw or raw.startswith(('.reg', '{', '}')):
            continue
        g = None
        m = re.match(r'^@(!?)(\w+)\s+', raw)
        if m:
            g = (m.group(1) == '!', m.group(2))
            raw = raw[m.end():]
        parts = raw.split(None, 1)
        op = parts[0]
        rest = parts[1] if len(parts) > 1 else ''
        ops = split_ops(rest)
        ins.append((g, op, ops, raw))
    return ins, labels


def split_ops(s):
    out, depth, cur = [], 0, ''
    for ch in s:
        if ch in '[{':
            depth += 1
        elif ch in ']}':
            depth -= 1
        if ch == ',' and depth == 0:
            out.append(cur.strip())
            cur = ''
        else:
            cur += ch
    if cur.strip():
        out.append(cur.strip())
    return out


class Bar:
    def __init__(self, count):
        self.count, self.pending, self.tx, self.phase = count, count, 0, 0

    def check(self, sim, key):
        if self.pending == 0 and self.tx == 0:
            self.phase += 1
            self.pending = self.count
            sim.wake(key)


class Sim:
    def __init__(self, text, shape, seed):
        self.ins, self.labels = parse(text)
        self.shape = shape
        self.rng = random.Random(seed)
        self.nt = int(re.search(r'\.reqntid (\d+)', text).group(1))  # 512 or 384, 32 more with the added warp (RWARP)
        extra = [int(v) for v in sys.argv[4:]]
        if shape == 'f':
            self.nq, self.heads = (extra + [2, 1][len(extra):])[:2]
        else:
            self.nq, self.heads = 0, 0
        self.tiles = self.nq * self.heads if shape == 'f' else (extra[0] if extra else 4)
        self.pending_clusters = list(range(1, self.tiles))
        self.bars = {}
        self.smem = {}
        self.glob = {}
        self.events = []
        self.seq = itertools.count()
        self.clock = 0
        self.threads = []
        for cta in range(2):
            for tid in range(self.nt):
                self.threads.append({'cta': cta, 'tid': tid, 'pc': 0, 'r': {}, 'state': 'run', 'wait': None})
        self.waiters = defaultdict(list)
        self.syncs = {}
        self.cluster_gen = [0, 0]
        self.errors = []

    # addresses
    def scta(self, cta, a):
        """(cta, offset) of a shared address used as .shared::cluster from CTA cta."""
        if a >= CL:
            return (a // CL - 1, a % CL - SH)
        return (cta, a - SH)

    def val(self, t, x):
        x = x.strip()
        if x.startswith('%'):
            return {'%tid.x': t['tid'], '%cluster_ctarank': t['cta'], '%ctaid.x': t['cta'], '%smid': t['cta'] * 2,
                    '%clock64': self.clock, '%globaltimer': self.clock}[x]
        if re.fullmatch(r'-?(0x[0-9a-fA-F]+|\d+)', x):
            return int(x, 0)
        if x == 'smem':
            return SH
        if x in ('tm0', 'tm1', 'tm2'):
            return x
        return t['r'].get(x, 0)

    def addr(self, t, x):
        m = re.fullmatch(r'\[(\w+)(?:\+(-?\w+))?\]', x.strip())
        base = self.val(t, m.group(1))
        return base if not m.group(2) else base + int(m.group(2), 0)

    def event(self, delay, fn):
        heapq.heappush(self.events, (self.clock + delay, next(self.seq), fn))

    def wake(self, key):
        for th in self.waiters.pop(key, []):
            th['state'] = 'run'

    def bar(self, key):
        if key not in self.bars:
            self.errors.append(f'uninitialized mbarrier {key}')
            self.bars[key] = Bar(1)
        return self.bars[key]

    def arrive(self, key, n=1):
        b = self.bar(key)
        b.pending -= n
        if b.pending < 0:
            self.errors.append(f'arrival count below zero at {key}')
        b.check(self, key)

    def complete_tx(self, key, n):
        b = self.bar(key)
        b.tx -= n
        b.check(self, key)

    def sync(self, t, key, n, elect=False):
        """a sync point of n threads; returns True when t may pass"""
        s = self.syncs.setdefault(key, {'gen': 0, 'in': []})
        mine = t.get('syncgen', {}).get(key)
        if mine is not None and mine < s['gen']:
            del t['syncgen'][key]
            return True
        if t not in s['in']:
            s['in'].append(t)
            t.setdefault('syncgen', {})[key] = s['gen']
        if len(s['in']) == n:
            low = min(s['in'], key=lambda q: q['tid'])
            for q in s['in']:
                q['elected'] = q is low
                if q is not t:
                    q['state'] = 'run'
            s['in'] = []
            s['gen'] += 1
            del t['syncgen'][key]
            return True
        t['state'] = 'sync'
        return False

    def step(self, t):
        if t['pc'] >= len(self.ins):
            t['state'] = 'done'
            return
        g, op, ops, raw = self.ins[t['pc']]
        r = t['r']
        if g is not None:
            p = bool(r.get(g[1], False))
            if g[0]:
                p = not p
            if not p:
                t['pc'] += 1
                return
        nxt = t['pc'] + 1
        V = lambda x: self.val(t, x)
        base = op.split('.')[0]
        typ = op.split('.')[-1]
        def W(name, v):
            r[name] = v
        try:
            if op.startswith('mov'):
                if ops[1].startswith('{'):
                    parts = [V(x) for x in ops[1][1:-1].split(',')]
                    W(ops[0], parts[0] if typ == 'b128' else (parts[0] & M32) | ((parts[1] & M32) << 32))
                elif typ == 'pred':
                    W(ops[0], bool(V(ops[1])))
                else:
                    v = V(ops[1])
                    W(ops[0], v & M32 if typ in ('u32', 'b32', 's32') and isinstance(v, int) else (v & 0xffff if typ in ('u16', 'b16') else v))
            elif base in ('add', 'sub', 'mul', 'div', 'shl', 'shr', 'and', 'or', 'xor'):
                a, b = V(ops[1]), V(ops[2])
                if base == 'and' and typ == 'pred':
                    W(ops[0], bool(a) and bool(b)); t['pc'] = nxt; return
                if base == 'or' and typ == 'pred':
                    W(ops[0], bool(a) or bool(b)); t['pc'] = nxt; return
                if isinstance(a, str):
                    W(ops[0], a); t['pc'] = nxt; return
                if typ in ('s32',) and base == 'shr':
                    a = a - (1 << 32) if a & 0x80000000 else a
                v = {'add': lambda: a + b, 'sub': lambda: a - b, 'mul': lambda: a * b, 'div': lambda: a // b,
                     'shl': lambda: a << b, 'shr': lambda: a >> b, 'and': lambda: a & b, 'or': lambda: a | b,
                     'xor': lambda: a ^ b}[base]()
                wide = '.wide' in op
                W(ops[0], v & (0xffffffffffffffff if typ.endswith('64') or wide else M32))
            elif base == 'setp':
                parts = op.split('.')
                cmp_, ty = parts[1], parts[-1]
                a, b = V(ops[1]), V(ops[2])
                if ty.startswith('s'):
                    bits = int(ty[1:])
                    a &= (1 << bits) - 1
                    b &= (1 << bits) - 1
                    a = a - (1 << bits) if a >> (bits - 1) & 1 else a
                    b = b - (1 << bits) if b >> (bits - 1) & 1 else b
                elif ty in ('u32', 'b32'):
                    b &= M32
                res = {'eq': a == b, 'ne': a != b, 'lt': a < b, 'ge': a >= b, 'gt': a > b, 'le': a <= b}[cmp_]
                if len(parts) == 4:
                    res = res and bool(V(ops[3]))
                W(ops[0], res)
            elif base == 'selp':
                W(ops[0], V(ops[1]) if V(ops[3]) else V(ops[2]))
            elif base == 'bra':
                nxt = self.labels[ops[0]]
            elif base == 'ret':
                t['state'] = 'done'
                return
            elif base == 'ld':
                if '.param' in op:
                    name = ops[1][1:-1]
                    W(ops[0], {'outp': OUT, 'logp': LOG, 'dstp': DST, 'nqp': self.nq, 'headsp': self.heads, 'tspinp': 0}[name])
                elif '.shared' in op:
                    a = self.addr(t, ops[1])
                    key = self.scta(t['cta'], a)
                    v = self.smem.get(key, 0)
                    if ops[0].startswith('{'):
                        q = ops[0][1:-1].split(',')
                        W(q[0].strip(), v)
                        W(q[1].strip(), 0)
                    else:
                        W(ops[0], v)
                else:
                    raise ValueError(raw)
            elif base == 'st':
                a = self.addr(t, ops[0])
                if '.global' in op:
                    self.glob[a] = V(ops[1]) if not ops[1].startswith('{') else 0
                else:
                    self.smem[self.scta(t['cta'], a)] = V(ops[1])
            elif base == 'cvta':
                v = V(ops[1])
                if '.param' in op:
                    W(ops[0], v)
                elif op.startswith('cvta.to.shared::cluster'):
                    W(ops[0], v - GEN)
                elif op.startswith('cvta.to.global'):
                    W(ops[0], v)
                elif op.startswith('cvta.shared'):
                    W(ops[0], GEN + CL * (t['cta'] + 1) + (v - SH) + SH)
                else:
                    raise ValueError(raw)
            elif base == 'cvt':
                v = V(ops[1])
                if op in ('cvt.u64.u32',):
                    W(ops[0], v & M32)
                elif op == 'cvt.u32.u64':
                    W(ops[0], v & M32)
                else:
                    W(ops[0], 0)
            elif base == 'mapa':
                a, k = V(ops[1]), V(ops[2])
                if op == 'mapa.u64':
                    off = (a - GEN) % CL
                    W(ops[0], GEN + CL * (k + 1) + off)
                else:
                    cta, off = self.scta(t['cta'], a)
                    W(ops[0], CL * (k + 1) + off + SH)
            elif base == 'mbarrier':
                if op.startswith('mbarrier.init'):
                    key = self.scta(t['cta'], self.addr(t, ops[0]))
                    self.bars[key] = Bar(V(ops[1]))
                elif op.startswith('mbarrier.try_wait'):
                    key = self.scta(t['cta'], self.addr(t, ops[1]))
                    par = V(ops[2]) & 1
                    b = self.bar(key)
                    ok = (b.phase & 1) != par
                    if not ok:
                        t['state'] = 'wait'
                        self.waiters[key].append(t)
                        return
                    W(ops[0], True)
                elif op.startswith('mbarrier.arrive.expect_tx'):
                    key = self.scta(t['cta'], self.addr(t, ops[1]))
                    b = self.bar(key)
                    b.tx += V(ops[2])
                    self.arrive(key)
                elif op.startswith('mbarrier.arrive'):
                    key = self.scta(t['cta'], self.addr(t, ops[1]))
                    self.arrive(key, V(ops[2]) if len(ops) > 2 else 1)
                else:
                    raise ValueError(raw)
            elif op.startswith('cp.async.bulk.tensor'):
                dst = self.scta(t['cta'], self.addr(t, ops[0]))
                tm = re.match(r'\[(\w+)', ops[1]).group(1)
                sym = V(tm)
                nbytes = (16384 if sym == 'tm0' else 8192) if self.shape == 'f' else 16384
                if dst[1] < 0 or dst[1] + nbytes > (232448 if self.shape == 'f' else 230400):
                    self.errors.append(f'copy out of shared memory {dst}')
                key = self.scta(t['cta'], self.addr(t, ops[2]))
                self.event(self.rng.randint(1, 3000), lambda key=key, n=nbytes: self.complete_tx(key, n))
            elif op.startswith('tcgen05.commit'):
                a = self.addr(t, ops[0])
                cta, off = self.scta(t['cta'], a)
                for k in (0, 1):
                    self.event(self.rng.randint(1, 2000), lambda key=(k, off): self.arrive(key))
            elif op.startswith('tcgen05.mma'):
                pass
            elif op.startswith('clusterlaunchcontrol.try_cancel'):
                resp = self.scta(t['cta'], self.addr(t, ops[0]))[1]
                mb = self.scta(t['cta'], self.addr(t, ops[1]))[1]
                def fire(resp=resp, mb=mb):
                    if self.pending_clusters:
                        c = self.pending_clusters.pop(0)
                        v = (True, 2 * c)
                    else:
                        v = (False, 0)
                    for k in (0, 1):
                        self.smem[(k, resp)] = v
                        self.complete_tx((k, mb), 16)
                self.event(self.rng.randint(100, 3000), fire)
            elif op.startswith('clusterlaunchcontrol.query_cancel.is_canceled'):
                W(ops[0], bool(V(ops[1])[0]))
            elif op.startswith('clusterlaunchcontrol.query_cancel.get_first_ctaid'):
                W(ops[0], V(ops[1])[1])
            elif op.startswith('elect.sync'):
                if not self.sync(t, ('w', t['cta'], t['tid'] // 32, t['pc']), 32):
                    return
                W(ops[0].split('|')[1], t['elected'])
            elif op.startswith('bar.warp.sync') or ('.sync.aligned' in op and op.startswith('tcgen05')):
                if not self.sync(t, ('w', t['cta'], t['tid'] // 32, t['pc']), 32):
                    return
                if op.startswith('tcgen05.alloc'):
                    self.smem[self.scta(t['cta'], self.addr(t, ops[0]))] = 0
                elif op.startswith('tcgen05.ld'):
                    for x in ops[0][1:-1].split(','):
                        W(x.strip(), 0)
            elif op.startswith('bar.sync'):
                if not self.sync(t, ('b', t['cta'], V(ops[0])), V(ops[1])):
                    return
            elif op.startswith('barrier.cluster.arrive'):
                t['cgen'] = self.cluster_gen[0]
                self.cluster_gen[1] += 1
                if self.cluster_gen[1] == 2 * self.nt:
                    self.cluster_gen = [self.cluster_gen[0] + 1, 0]
                    self.wake('cluster')
            elif op.startswith('barrier.cluster.wait'):
                if self.cluster_gen[0] <= t['cgen']:
                    t['state'] = 'wait'
                    self.waiters['cluster'].append(t)
                    return
            elif op.startswith(('fence', 'tcgen05.fence', 'tcgen05.wait', 'tcgen05.relinquish', 'tcgen05.dealloc')):
                pass
            elif base == 'red' or base == 'atom':
                pass
            else:
                raise ValueError('unknown ' + raw)
        except (KeyError, TypeError, AttributeError, IndexError) as e:
            raise RuntimeError(f'{raw!r} cta {t["cta"]} tid {t["tid"]}: {e!r}')
        t['pc'] = nxt

    def run(self, limit=60_000_000):
        steps = 0
        while True:
            while self.events and self.events[0][0] <= self.clock:
                heapq.heappop(self.events)[2]()
            live = [t for t in self.threads if t['state'] == 'run']
            if not live:
                if all(t['state'] == 'done' for t in self.threads):
                    return 'done'
                if not self.events:
                    return 'deadlock'
                self.clock = self.events[0][0]
                continue
            t = self.rng.choice(live)
            for _ in range(self.rng.randint(1, 200)):
                self.step(t)
                self.clock += 1
                steps += 1
                if t['state'] != 'run':
                    break
            if steps > limit:
                return 'limit'


def main():
    path, shape, seed = sys.argv[1], sys.argv[2], int(sys.argv[3])
    s = Sim(open(path).read(), shape, seed)
    res = s.run()
    print('result', res, 'clock', s.clock, 'errors', s.errors[:5])
    if res != 'done':
        where = defaultdict(int)
        for t in s.threads:
            if t['state'] != 'done':
                lab = max((v, k) for k, v in s.labels.items() if v <= t['pc'])[1]
                where[(t['cta'], t['tid'] // 32, t['state'], lab, s.ins[t['pc']][3][:60])] += 1
        for k, v in sorted(where.items())[:30]:
            print(' ', v, k)
        return
    # the harness's checks, on the out rows and logs
    g = s.glob
    w = lambda cta, i: g.get(OUT + cta * 64 + 4 * i, 0)
    n = w(0, 0)
    sched = [g.get(LOG + 0 * 2048 + 256 + 4 * i, -1) for i in range(n)]
    sched = [-1 if v == M32 else v for v in sched]
    tiles = [0] + sched[:-1]
    print('responses', sched, 'tiles', tiles, 'last -1', sched[-1] == -1)
    rwarp = s.nt in (544, 416)  # the added warp (RWARP): role 7, in both CTAs (fa4) or the even one (the GEMM)
    roles = [0, 1, 2, 4, 5, 6] + [7] * rwarp if shape == 'f' else [0, 1, 4, 5]
    bad = 0
    for cta in (0, 1):
        rl = roles + ([2, 3] + [7] * rwarp if shape == 'g' and cta == 0 else [])
        for role in rl:
            l = [g.get(LOG + cta * 2048 + 256 * role + 4 * i, -1) for i in range(n)]
            l = [-1 if v == M32 else v for v in l]
            if l != sched:
                bad += 1
                print('role mismatch cta', cta, 'role', role, l)
    nkv = lambda x: 4 * (s.nq - 1 - (x // 2) // s.heads + 1)
    fills = sum(2 * nkv(x) if shape == 'f' else 128 for x in tiles)
    waits = (fills + (2 * len(tiles) if shape == 'f' else 0)) * rwarp  # the added warp's FULL waits: every fill
    for cta in (0, 1):
        print('cta', cta, 'rank+1', w(cta, 1), 'n', w(cta, 0), 'full0', hex(w(cta, 3)), 'fills', w(cta, 12), '/', fills,
              'drained', w(cta, 13), 'issued', w(cta, 14), '/', len(tiles), 'relay_waits', w(cta, 15), '/',
              waits if cta == 0 else 0)
    print('coverage ok', sorted(tiles) == [2 * c for c in range(s.tiles)], 'role_mismatch', bad)


main()
