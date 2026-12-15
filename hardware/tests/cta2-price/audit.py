"""The cta2-price SASS check, on `cuobjdump -sass` of the cubin an arm runs, beside its shape's B (the kernel as written).
Usage: python3 -I -B audit.py ARM.sass B.sass KEY=VALUE...   (the arm's probe defines)
       python3 -I -B audit.py --delta ARM.sass OTHER.sass     (the opcode multiset ARM minus OTHER, one per line)

Parsing and paths are ../cta2-pair/audit.py's: instruction-level control flow from branch targets and fall-through, plus
ptxas's jump tables: a BRX fed by an LDC from constant bank 2 jumps to the words of the cubin's .nv.constant2.probe
(read from the .cubin beside the listing; the first preflight's fa4 builds lower the role dispatch so); "some
path from X to Y avoids Z" holds when Y stays reachable from X once the Z instructions are cut. Opcode families (B300
spellings in T1447's listings): the paired MMA UTC*MMA with .2CTA, the commit UTCBAR, the tensor copy UTMALDG, mbarrier
waits SYNCS.PHASECHK*, arrives SYNCS.ARRIVE*, a .release.cluster's MEMBAR.ALL.GPU (with MEMBAR.ALL.CTA, ERRBAR and
CGAERRBAR, T743), a .acquire.cluster wait's CCTL.IVALL (T159), the clock read CS2R ... SR_CLOCK*. An absent family the
kernel needs (the MMA, the commit, the copy, a wait, an arrive) is UNDECIDED, never PASS.
Every arm: every MMA is .2CTA; the arm holds at least as many waits, arrives, MEMBAR.ALL.GPU and CCTL.IVALL as its PTX
adds over B at its static sites (the counts below; ptxas may duplicate a site, never drop one it keeps), and exactly B's
MEMBAR.ALL.GPU when its PTX adds no .release.cluster:
  EREACQ (and RELAY 1, 2, whose relay follows that wait): SHAPE 1 6 waits (four KV fills, two Q fills), SHAPE 2 1.
  RELAY 1, 2: SHAPE 1 9 relays (six fills, the KV drain, two Q drains), each a MEMBAR.ALL.GPU, and 9 EMPTY waits made
    .acquire.cluster, each a CCTL.IVALL; SHAPE 2 2 and 2. RELAY 1: some copy is reachable from a MEMBAR.ALL.GPU
    without passing a wait (the relay precedes its fill's copies); RELAY 2: some MEMBAR.ALL.GPU is reachable from a
    copy without passing a wait (the relay follows them). RELAY 3: SHAPE 1 4 relays (the K, V and two Q FULL waits),
    SHAPE 2 1, and some MMA is reachable from a MEMBAR.ALL.GPU without passing a wait (the relay sits between the MMA
    thread's FULL wait and its MMAs); 9 or 2 CCTL.IVALL as RELAY 1. Each path shape must be absent from B's listing
    (else UNDECIDED: the check could not tell the relay's place).
  RELAY 4, 5, 6 (the added warp): its waits, SHAPE 1 8 (six FULL waits, two response waits), SHAPE 2 2 (RELAY 6 3), its hand-back
    arrives, SHAPE 1 2, SHAPE 2 1, its relays' arrives, SHAPE 1 6, SHAPE 2 1 (RELAY 5 twice as many, the even EMPTY's
    too; RELAY 6 SHAPE 2 2, two per pair), and 9 or 2 CCTL.IVALL as RELAY 1. Its fences: RELAY 4, 5 one MEMBAR.ALL.GPU
    per relay (SHAPE 1 6, SHAPE 2 1), RELAY 6 one per pair and no more (SHAPE 1 3, SHAPE 2 1: its relaxed arrives
    bare), and no more MEMBAR.ALL.GPU than B's
    reach a copy or an MMA on any path (B's own, the allocation's cluster barrier, reach every role; every relay sits on
    a warp that issues neither). NOFENCE (with RELAY 4) adds no .release.cluster, so B's MEMBAR.ALL.GPU exactly.
  EPSPIN: one more clock read than B.
  CLCREL: SHAPE 1 6 hand-backs (producer, MMA warp in each CTA, scheduler, correction, softmax and epilogue), SHAPE 2 4
    (producer, scheduler, MMA, consumers), each a MEMBAR.ALL.GPU; one CCTL.IVALL (the scheduler's wait).
  RESPACQ: SHAPE 1 6 response waits, SHAPE 2 4, each a CCTL.IVALL.
  MAPA, B128 add nothing countable: go.sh prints H9's opcode delta against RA's (the prediction: none in the loops).
An acquiring wait whose CCTL.IVALL is guarded and waits on no scoreboard is T516's miscompiled shape (a one-lane
.acquire.cluster query under ptxas 13.3): the check line reports how many there are (`t516_shape=`), which the price
does not need but the edit's meaning does. Verdict on the first line: PASS, FAIL (a count or path failed) or UNDECIDED;
exit 0, 1 or 3.
"""
import re, struct, sys
from collections import Counter

INSN = re.compile(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/')
CTRL = re.compile(r'^\s*/\* (0x[0-9a-f]{16}) \*/\s*$')
GUARD = re.compile(r'^@!?U?P[T0-9]+\s+')


def parse(path, name='probe'):
    """The instructions of one function: (addr, text, control word)."""
    ins, seen = [], False
    for line in open(path):
        m = re.match(r'\s*Function : (\S+)', line)
        if m:
            seen = m.group(1) == name
            continue
        if not seen:
            continue
        m = INSN.match(line)
        if m:
            ins.append([int(m.group(1), 16), ' '.join(m.group(2).split()), 0])
            continue
        m = CTRL.match(line)
        if m and ins:
            ins[-1][2] = int(m.group(1), 16)
    return ins


def op(text):
    return GUARD.sub('', text).split()[0]


def guarded(text):
    m = GUARD.match(text)
    return bool(m) and m.group(0).strip() not in ('@PT', '@UPT')


def jump_table(cubin, name='probe'):
    """The 32-bit words of the cubin's `.nv.constant2.<name>` section (ptxas's jump tables, read by `LDC c[0x2][...]`
    before a `BRX`), or None if the cubin cannot be read or has no such section."""
    try:
        d = open(cubin, 'rb').read()
    except OSError:
        return None
    if d[:4] != b'\x7fELF' or d[4] != 2:
        return None
    shoff, = struct.unpack_from('<Q', d, 0x28)
    shentsize, shnum, shstrndx = struct.unpack_from('<HHH', d, 0x3a)
    secs = [struct.unpack_from('<IIQQQQIIQQ', d, shoff + i * shentsize) for i in range(shnum)]
    strtab = secs[shstrndx][4]
    for sec in secs:
        if d[strtab + sec[0]:d.index(b'\0', strtab + sec[0])].decode() == f'.nv.constant2.{name}':
            return list(struct.unpack_from(f'<{sec[5] // 4}i', d, sec[4]))
    return None


def successors(ins, table=None):
    """Instruction-level control flow; None if an indirect branch makes it unknown (../cta2-pair/audit.py's). A `BRX
    Rn imm` whose Rn an `LDC Rn, c[0x2][...]` earlier in its block loads is a jump table (ptxas lowers fa4's role
    dispatch, a chain of warp-index tests, so): its successors are every word of `table` (the cubin's
    `.nv.constant2.<function>`) plus imm plus the next instruction's address, which must each be an instruction (the
    table's words are function offsets, so the sum is the word); any other indirect branch is unknown."""
    index = {a: i for i, (a, _, _) in enumerate(ins)}
    succ = []
    for i, (addr, text, _) in enumerate(ins):
        o = op(text)
        nxt = [i + 1] if i + 1 < len(ins) else []
        if o.startswith('BRX') and table:
            m = re.match(r'BRX (R\d+) (-?0x[0-9a-f]+)$', GUARD.sub('', text))
            if not m or guarded(text):
                return None
            reg, imm = m.group(1), int(m.group(2), 16)
            j = i - 1
            while j >= 0 and not op(ins[j][1]).startswith(('BRA', 'BRX', 'EXIT', 'RET')):
                if re.match(rf'LDC {reg}, c\[0x2\]\[', GUARD.sub('', ins[j][1])):
                    break
                j -= 1
            else:
                return None
            targets = [index.get(w + imm + addr + 16) for w in table]
            if None in targets:
                return None
            succ.append(sorted(set(targets)))
            continue
        if o.startswith(('BRX', 'JMX', 'JMP')):
            return None
        if o.startswith('CALL'):
            succ.append(nxt)
        elif o.startswith('BRA'):
            target = index.get(int(re.findall(r'0x[0-9a-f]+', text)[-1], 16))
            if target is None:
                return None
            operands = GUARD.sub('', text).split(None, 1)[1].split(',')
            conditional = guarded(text) or len(operands) > 1
            succ.append([target] + (nxt if conditional else []))
        elif o == 'EXIT' or o.startswith(('BPT', 'RET')):
            succ.append(nxt if guarded(text) else [])
        else:
            succ.append(nxt)
    return succ


def reach(starts, edges, cut):
    """Instructions reachable from starts (their successors, not the starts themselves unless re-entered), not
    continuing through a cut instruction."""
    seen, todo = set(), [s for i in starts for s in edges[i]]
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        if i not in cut:
            todo.extend(edges[i])
    return seen


def families(ins):
    f = {k: [] for k in ('mma', 'commit', 'copy', 'wait', 'arrive', 'gpu', 'cctl', 'clock')}
    for i, (_, text, _) in enumerate(ins):
        o = op(text)
        if re.match(r'UTC.*MMA', o):
            f['mma'].append(i)
        elif o.startswith('UTCBAR'):
            f['commit'].append(i)
        elif o.startswith('UTMALDG'):
            f['copy'].append(i)
        elif o.startswith('SYNCS.PHASECHK'):
            f['wait'].append(i)
        elif o.startswith('SYNCS.ARRIVE'):
            f['arrive'].append(i)
        elif o == 'MEMBAR.ALL.GPU':
            f['gpu'].append(i)
        elif o.startswith('CCTL.IVALL'):
            f['cctl'].append(i)
        elif o == 'CS2R' and 'SR_CLOCK' in text:
            f['clock'].append(i)
    return f


def main(argv):
    if argv[1] == '--delta':
        a = Counter(op(t) for _, t, _ in parse(argv[2]))
        b = Counter(op(t) for _, t, _ in parse(argv[3]))
        for k in sorted(set(a) | set(b)):
            if a[k] != b[k]:
                print(f'{a[k] - b[k]:+d} {k}')
        return 0
    defs = dict(kv.split('=', 1) for kv in argv[3:])
    val = lambda k: int(defs.get(k, '0'))
    shape, relay = val('SHAPE'), val('RELAY')
    ins, base = parse(argv[1]), parse(argv[2])
    table = jump_table(re.sub(r'\.sass$', '.cubin', argv[1]))
    base_table = jump_table(re.sub(r'\.sass$', '.cubin', argv[2]))
    if not ins or not base:
        print('UNDECIDED no function probe in a listing')
        return 3
    f, fb = families(ins), families(base)
    missing = [k for k in ('mma', 'commit', 'copy', 'wait', 'arrive') if not f[k]]
    if missing:
        print('UNDECIDED no ' + ', '.join(missing) + ' (an opcode spelling this audit does not know)')
        return 3
    edges = successors(ins, table)
    if edges is None:
        print('UNDECIDED an indirect branch whose targets the cubin beside the listing does not give')
        return 3
    fails = []
    if any('2CTA' not in op(ins[i][1]) for i in f['mma']):
        fails.append('an MMA is not .2CTA')
    need = Counter()
    one = shape == 1
    if val('EREACQ') or relay in (1, 2):  # the relay's FULL wait is E-reacquire's
        need['wait'] += 6 if one else 1
    fenced = relay >= 4 and not val('NOFENCE')  # the added warp's relays carry a fence
    if relay >= 4:  # the added warp: its FULL and response waits, its hand-back, its relays
        need['wait'] += 8 if one else (3 if relay == 6 else 2)
        relays = {4: (6, 1), 5: (12, 2), 6: (6, 2)}[relay][0 if one else 1]  # the relays' arrives: fa4, the GEMM
        need['arrive'] += (2 if one else 1) + relays
    if fenced:
        need['gpu'] += (3 if relay == 6 else 6) if one else 1
    if relay in (1, 2):
        need['gpu'] += 9 if one else 2
    if relay == 3:
        need['gpu'] += 4 if one else 1
    if relay:
        need['cctl'] += 9 if one else 2
    if val('EPSPIN'):
        need['clock'] += 1
    if val('CLCREL'):
        need['gpu'] += 6 if one else 4
        need['cctl'] += 1
    if val('RESPACQ'):
        need['cctl'] += 6 if one else 4
    got = {k: len(f[k]) - len(fb[k]) for k in ('wait', 'arrive', 'gpu', 'cctl', 'clock')}
    for k, n in need.items():
        if got[k] < n:
            fails.append(f'{k} +{got[k]} over B, the PTX adds {n}')
    if not need['gpu'] and got['gpu']:
        fails.append(f'gpu +{got["gpu"]} over B, the PTX adds none')
    if relay == 6 and got['gpu'] > need['gpu']:  # one fence for two relays, the relaxed arrives bare
        fails.append(f'gpu +{got["gpu"]} over B, more than one per pair ({need["gpu"]})')
    def placed(fam, ed, kind):
        """RELAY 1: a copy follows a MEMBAR.ALL.GPU with no wait between; 2: a MEMBAR.ALL.GPU follows a copy so; 3: an
        MMA follows a MEMBAR.ALL.GPU so."""
        cut = set(fam['wait'])
        if kind == 1:
            return any(set(fam['copy']) & reach([m], ed, cut) for m in fam['gpu'])
        if kind == 2:
            return bool(set(fam['gpu']) & reach(fam['copy'], ed, cut))
        return any(set(fam['mma']) & reach([m], ed, cut) for m in fam['gpu'])
    shape_name = {1: 'the relay before its copies', 2: 'the relay after its copies', 3: 'the relay on the MMA thread'}
    if fenced:
        def feeding(fam, ed):
            """The MEMBAR.ALL.GPU from which some copy or MMA is reachable."""
            return [m for m in fam['gpu'] if (set(fam['copy']) | set(fam['mma'])) & reach([m], ed, set())]
        base_edges = successors(base, base_table)
        if base_edges is None:
            print('UNDECIDED an indirect branch in B')
            return 3
        hit, base_hit = feeding(f, edges), feeding(fb, base_edges)
        if len(hit) > len(base_hit):
            fails.append(f'{len(hit)} MEMBAR.ALL.GPU reach a copy or an MMA, B {len(base_hit)} (at '
                         f'{", ".join(f"{ins[m][0]:05x}" for m in hit)}): a relay is not on a warp of its own')
    elif relay in (1, 2, 3):
        base_edges = successors(base, base_table)
        if base_edges is None or placed(fb, base_edges, relay):
            print(f'UNDECIDED B already has the path shape of {shape_name[relay]}, or an indirect branch')
            return 3
        if not placed(f, edges, relay):
            fails.append(f'no path shape of {shape_name[relay]} (a MEMBAR.ALL.GPU and a '
                         f'{"MMA" if relay == 3 else "copy"} with no wait between)')
    t516 = sum(1 for i in f['cctl'] if guarded(ins[i][1]) and (ins[i][2] >> 52) & 0x3f == 0)
    counts = ' '.join(f'{k}={len(v)}(B {len(fb[k])})' for k, v in f.items())
    verdict = 'FAIL ' + '; '.join(fails) if fails else 'PASS'
    print(f'{verdict} | {counts} t516_shape={t516} instructions={len(ins)}(B {len(base)})')
    for k in ('gpu', 'cctl'):
        for i in f[k]:
            a, text, ctrl = ins[i]
            print(f'  {k} {a:05x} {text} wait_mask=0x{(ctrl >> 52) & 0x3f:02x}')
    return 1 if fails else 0


if __name__ == '__main__':
    try:
        sys.exit(main(sys.argv))
    except BrokenPipeError:
        sys.stdout = None
