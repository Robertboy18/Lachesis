"""Classify every mbarrier.init site in cuobjdump SASS: its lowering, and whether the next hand-off or barrier
operation of the same thread waits for it. Usage: python3 -I audit.py FILE.sass ...

An init is a `SYNCS.EXCH.64 URZ, ...` or an `STS.64` whose register pair holds the init encoding (high word = low
word << 10: count c gives low (2^20 - c) << 1). The scan runs forward in address order (branches are noted, not
followed) to the first hand-off (BAR.SYNC/ARV/RED, UCGABAR_ARV, EXIT) or same-thread barrier operation (UTCBAR,
UBLKCP, UTMALDG, SYNCS.ARRIVE*, SYNCS.PHASECHK*). Verdicts:
  held      EXCH: an instruction up to that point waits on the exchange's write scoreboard;
            STS.64: FENCE.VIEW.ASYNC.S then SYNCS.CCTL.IVALL follow, and something up to that point waits on the IVALL.
  not-held  neither.
store= gives the first ordinary store after the init (a flag hand-off) and whether the init is held by it; in the
flag rows only store= matters, since the scan's end is then unrelated code. A SUMMARY line per file counts queries,
16-byte shared stores, exchanges and IVALLs, to show a flood survived ptxas.
Control words use the Volta-family layout: stall bits 41-44, write barrier 46-48, read barrier 49-51, wait mask 52-57."""
import re, sys

INSN = re.compile(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/')
CTRL = re.compile(r'\s*/\* (0x[0-9a-f]{16}) \*/\s*$')
END = re.compile(r'\bBAR\.(SYNC|ARV|RED)\b|UCGABAR_ARV|\bEXIT\b|UTCBAR|UBLKCP|UTMALDG|SYNCS\.ARRIVE|SYNCS\.PHASECHK')


def parse(path):
    funcs, cur, pend = {}, None, None
    for line in open(path):
        m = re.match(r'\s*Function : (\S+)', line)
        if m:
            cur = m.group(1)
            funcs[cur] = []
            continue
        m = INSN.match(line)
        if m and cur:
            pend = (int(m.group(1), 16), ' '.join(m.group(2).split()))
            continue
        m = CTRL.match(line)
        if m and pend and cur:
            hi = int(m.group(1), 16)
            funcs[cur].append(pend + ((hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 63))
            pend = None
    return funcs


def op(text):
    return re.sub(r'^@!?U?P[T0-9]+\s+', '', text).split()[0]


def dest(text):
    parts = re.sub(r'^@!?U?P[T0-9]+\s+', '', text).split(None, 1)
    return parts[1].split(',')[0].strip() if len(parts) > 1 else ''


def value(ins, i, reg):
    """The value of reg at instruction i: ('imm', n), ('shl', src, n) or None, from its last writer."""
    for j in range(i - 1, max(-1, i - 60), -1):
        t = ins[j][1]
        if dest(t) != reg:
            continue
        m = re.search(r'(?:MOV|IMAD\.MOV\.U32)\s+\S+,\s+(?:RZ,\s+RZ,\s+)?(0x[0-9a-f]+|\d+)$', re.sub(r'^@!?U?P[T0-9]+\s+', '', t))
        if m:
            return ('imm', int(m.group(1), 0))
        m = re.search(r'SHF\.L\.U32\s+\S+,\s+(R\d+)(?:\.reuse)?,\s+(0x[0-9a-f]+|\d+),\s+RZ', t)
        if m:
            return ('shl', m.group(1), int(m.group(2), 0))
        m = re.search(r'IMAD\.SHL\.U32\s+\S+,\s+(R\d+)(?:\.reuse)?,\s+(0x[0-9a-f]+|\d+),\s+RZ', t)
        if m:
            n = int(m.group(2), 0)
            return ('shl', m.group(1), n.bit_length() - 1) if n & (n - 1) == 0 else None
        return None
    return None


def is_init_store(ins, i):
    m = re.search(r'\bSTS\.64\s+\[[^\]]*\],\s+R(\d+)', ins[i][1])
    if not m:
        return False
    lo, hi = value(ins, i, f'R{m.group(1)}'), value(ins, i, f'R{int(m.group(1)) + 1}')
    if lo and hi and lo[0] == hi[0] == 'imm':
        return hi[1] == (lo[1] << 10) & 0xffffffff and lo[1] & 1 == 0 and lo[1] >> 21 == 0
    return bool(lo and hi and lo[0] == hi[0] == 'shl' and lo[1] == hi[1] and (lo[2], hi[2]) == (1, 11))


STORE = re.compile(r'^(STS|STG|ST|ATOMS|ATOMG|ATOM|REDG|RED)\b')


def sites(path):
    for fn, ins in parse(path).items():
        for i, (a, t, wb, rb, w) in enumerate(ins):
            exch = 'SYNCS.EXCH.64' in t and 'URZ,' in t
            if not (exch or is_init_store(ins, i)):
                continue
            seq, held, branch, ivall, end, store = [], None, False, None, 'none', 'none'
            for j in range(i + 1, min(len(ins), i + 200)):
                aj, tj, wbj, rbj, wj = ins[j]
                o = op(tj)
                if exch and held is None and wb != 7 and wj >> wb & 1:
                    held = f'{aj:04x} {o}'
                if not exch and 'SYNCS.CCTL.IVALL' in tj and any('FENCE.VIEW.ASYNC.S' in ins[k][1] for k in range(i + 1, j)):
                    ivall = wbj
                elif not exch and ivall is not None and held is None and ivall != 7 and wj >> ivall & 1:
                    held = f'{aj:04x} {o} on IVALL'
                if o.startswith('BRA') or o == 'BRX':
                    branch = True
                if re.search(r'FENCE|MEMBAR|CCTL|ERRBAR', o):
                    seq.append(o)
                if store == 'none' and STORE.match(o) and not is_init_store(ins, j):
                    store = f'{aj:04x} {o} {"held" if held else "not-held"}'
                if END.search(tj) and not ('SYNCS.EXCH' in tj):
                    end = f'{aj:04x} {o}'
                    break
            yield fn, a, 'EXCH' if exch else 'STS.64', 'held' if held else 'not-held', held or '-', end, store, branch, ' '.join(seq) or '-'


def summary(path):
    """Instruction counts that show a flood survived ptxas: queries (SYNCS.PHASECHK) and 16-byte shared stores."""
    ins = [t for f in parse(path).values() for _, t, _, _, _ in f]
    count = lambda pat: sum(1 for t in ins if re.search(pat, t))
    p, s128, x, iv = count(r"SYNCS\.PHASECHK"), count(r"\bSTS\.128\b"), count(r"SYNCS\.EXCH\.64"), count(r"SYNCS\.CCTL\.IVALL")
    return f'phasechk={p}\tsts128={s128}\texch={x}\tivall={iv}'


if __name__ == '__main__':
    for path in sys.argv[1:]:
        name = path.split('/')[-1]
        for fn, a, low, verdict, by, end, store, branch, seq in sites(path):
            print(f'{name}\t{a:04x}\t{low}\t{verdict}\tby={by}\tend={end}\tstore={store}\t{"branch" if branch else ""}\t{seq}')
        print(f'{name}\tSUMMARY\t{summary(path)}')
