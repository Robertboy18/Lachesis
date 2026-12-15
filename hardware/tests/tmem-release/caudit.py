#!/usr/bin/env python3
"""SASS audit for consumer.cu (T1522): for every kernel kc<OP,SY,SH,CP>, where the consumer's Tensor Memory operation
sits relative to its flag loads, and whether the flag's value has returned before the operation can issue.

Usage: caudit.py <cuobjdump -sass listing> [build label]   (one TSV line per kernel)
       caudit.py --summary caudit-<build>.tsv ...           (one line per kernel, one column per build)
       caudit.py --excerpt <listing> <build> op,sy,sh,cp ... (the code from the first flag load to the operation)
       caudit.py --fq <listing> <build>                    (whether each F kernel is its Q twin but for NOPs)
       caudit.py --producer <listing> <build>              (whether each producer release waits on its access)

The operation: tcgen05.ld's LDTM.x16 (op ld), tcgen05.st's STTM.x16 (op st) or the UTCHMMA (op mma), the first after
the trial's rendezvous (`BAR.SYNC 0x1, 0x40`); the producer's access is the other kind, the flood's loads are x32. Flag
loads: every LDS or LDG after the rendezvous and before the final __syncthreads (the consumer reads nothing else from
memory in a trial), but never-executed `@!PT` ones. For each flag load, its wait: the first later instruction (in layout order) that waits
on the load's write scoreboard (its wait mask, or DEPBAR.LE SBn, 0), searched up to the first BRA, EXIT or the
operation. "every load waited" means each flag load is waited before control leaves its straight-line run and before
the operation, so on every path the operation issues after the last flag load executed has returned its value; this
holds whether the wait is the acquire's own (a NOP or CCTL.IVALL after the load), a compare feeding the loop's branch,
or a fence. "op straight after a load" means some flag load reaches the operation with no BRA between (no branch to
order it; the shape N). The operation's own wait mask is listed with the instruction that last set each scoreboard.

Columns: build op sy sh cp | op (address and instruction) | position (op after or before the flag loads) |
flag_loads (count, instruction kinds) | every_load_waited (yes, or the unwaited loads) | waits (per load: by what) |
op_straight_after_load | op_waits_on.
"""
import re
import sys
from audit import parse, opname, waits_on

OP = {0: "ld", 1: "st", 2: "mma"}
SY = {0: "cta", 1: "cluster", 2: "gpu", 3: "rfence", 4: "relaxed"}
SH = {0: "L", 1: "U", 2: "O", 3: "N", 4: "P", 5: "PN"}
CP = {0: "Q", 1: "F", 2: "E", 3: "R"}


def is_jump(op):
    n = opname(op)
    return n.startswith(('BRA', 'EXIT', 'CALL', 'RET', 'BRX', 'JMP'))


def setter(code, a, sb):
    for x in range(a - 1, -1, -1):
        if sb in (code[x]["rd"], code[x]["wr"]):
            return '%s@%04x.%s' % (opname(code[x]["op"]), code[x]["addr"], 'wr' if code[x]["wr"] == sb else 'rd')
    return '?'


def audit_kernel(code, op):
    bars = [i for i, x in enumerate(code) if re.search(r'BAR\.SYNC\S* 0x1, 0x40', x["op"])]
    if not bars:
        return None
    rb = bars[0]
    want = {0: 'LDTM.x16', 1: 'STTM.x16', 2: 'UTCHMMA'}[op]
    a = next((i for i in range(rb, len(code)) if opname(code[i]["op"]).startswith(want)), None)
    if a is None:
        return ['NO OP FOUND'] + [''] * 6
    # Flag loads: LDS/LDG after the rendezvous and before the final __syncthreads (BAR.SYNC 0x0), whose binning reads
    # the records; in E rows they follow the operation.
    end = next((i for i in range(rb + 1, len(code)) if re.search(r'BAR\.SYNC\S* 0x0\s*;?$', code[i]["op"])), len(code))
    # `@!PT` instructions never execute (the driver's JIT puts four `@!PT LDS RZ, [RZ]` before each MEMBAR.ALL.CTA).
    loads = [i for i in range(rb, end)
             if opname(code[i]["op"]).startswith(('LDS', 'LDG')) and not opname(code[i]["op"]).startswith('LDSM')
             and not code[i]["op"].startswith('@!PT ')]
    before = [i for i in loads if i < a]
    after = [i for i in loads if i > a]
    position = 'op after %d loads' % len(before) + (', before %d' % len(after) if after else '')
    kinds = sorted(set(opname(code[i]["op"]) for i in loads))
    waits, unwaited, straight = [], [], False
    for i in loads:
        sb = code[i]["wr"]
        how = None
        for x in range(i + 1, len(code)):
            if sb is not None and waits_on(code[x], sb):
                how = '%s@%04x' % (opname(code[x]["op"]), code[x]["addr"])
                break
            if x == a:
                straight = True
                how = 'NOT before op'
                break
            if is_jump(code[x]["op"]):
                how = 'NOT before %s@%04x' % (opname(code[x]["op"]), code[x]["addr"])
                break
        if how is None:
            how = 'NOT (end)'
        waits.append('%s@%04x:%s' % (opname(code[i]["op"]), code[i]["addr"], how))
        if how.startswith('NOT'):
            unwaited.append('%04x' % code[i]["addr"])
    # Straight-line reach: a flag load with the operation later and no jump between, even if waited.
    for i in before:
        if not any(is_jump(code[x]["op"]) for x in range(i + 1, a)):
            straight = True
    ow = ','.join('SB%d=%s' % (sb, setter(code, a, sb)) for sb in code[a]["wait"]) or 'none'
    return ['%04x %s' % (code[a]["addr"], code[a]["op"]), position, '%d %s' % (len(loads), '/'.join(kinds)),
            'yes' if not unwaited else 'NO: ' + ','.join(unwaited), ' '.join(waits), 'yes' if straight else 'no', ow]


def summary(paths):
    """One line per kernel: per build, W (every flag load waited before the operation can issue), - (some load not),
    then s if some flag load reaches the operation with no branch between; E rows: the operation precedes the loads."""
    tab, builds = {}, []
    for f in paths:
        for i, l in enumerate(open(f)):
            if i == 0:
                continue
            c = l.rstrip('\n').split('\t')
            b, key = c[0], tuple(c[1:5])
            if b not in builds:
                builds.append(b)
            v = ('W' if c[8] == 'yes' else '-' if c[8].startswith('NO') else '?') + ('s' if c[10] == 'yes' else '')
            if c[6].startswith('op after 0 loads'):
                v = 'E' + v
            tab.setdefault(key, {})[b] = v
    print('op\tsy\tsh\tcp\t' + '\t'.join(builds))
    for k in tab:
        print('\t'.join(k) + '\t' + '\t'.join(tab[k].get(b, '.') for b in builds))


def excerpt(path, build, keys):
    """The instructions from the trial's first flag load (or the operation, if earlier) to the operation, with control
    bits, for each kernel named op,sy,sh,cp."""
    funcs = parse(path)
    inv = lambda d, v: [k for k, x in d.items() if x == v][0]
    for key in keys:
        o, s, h, c = key.split(',')
        name = '_Z2kcILi%dELi%dELi%dELi%dEEv7CParams' % (inv(OP, o), inv(SY, s), inv(SH, h), inv(CP, c))
        code = funcs[name]
        rb = [i for i, x in enumerate(code) if re.search(r'BAR\.SYNC\S* 0x1, 0x40', x["op"])][0]
        want = {'ld': 'LDTM.x16', 'st': 'STTM.x16', 'mma': 'UTCHMMA'}[o]
        a = next(i for i in range(rb, len(code)) if opname(code[i]["op"]).startswith(want))
        lo = next((i for i in range(rb, len(code)) if opname(code[i]["op"]).startswith(('LDS', 'LDG'))
                   and not code[i]["op"].startswith('@!PT ')), a)
        lo = min(lo, a)
        print('== %s %s (%s): %s .. %s' % (build, key, name, '%04x' % code[lo]["addr"], '%04x' % code[a]["addr"]))
        for x in code[lo:a + 1]:
            print('  %04x  %-58s %s' % (x["addr"], x["op"][:58],
                                        ' '.join(filter(None, ['wr=SB%d' % x["wr"] if x["wr"] is not None else '',
                                                               'rd=SB%d' % x["rd"] if x["rd"] is not None else '',
                                                               'wait=' + ','.join('SB%d' % w for w in x["wait"])
                                                               if x["wait"] else '']))))


def f_vs_q(path, build):
    """For each F kernel, whether its code from the trial's rendezvous to the consumer's operation (instructions and
    scoreboard bits) equals its Q twin's once NOPs and .reuse hints are dropped and immediates and branch targets
    masked: the after-fence then compiles to NOPs alone there."""
    norm = {}
    for name, code in parse(path).items():
        m = re.match(r'_Z2kcILi(\d)ELi(\d)ELi(\d)ELi(\d)EEv7CParams', name)
        if m:
            key = tuple(map(int, m.groups()))
            rb = [i for i, x in enumerate(code) if re.search(r'BAR\.SYNC\S* 0x1, 0x40', x["op"])][0]
            want = {0: 'LDTM.x16', 1: 'STTM.x16', 2: 'UTCHMMA'}[key[0]]
            a = next(i for i in range(rb, len(code)) if opname(code[i]["op"]).startswith(want))
            norm[key] = [(re.sub(r'0x[0-9a-f]+', 'X', i["op"].replace('.reuse', '')), i["wr"], i["rd"], tuple(i["wait"]))
                         for i in code[rb:a + 1] if opname(i["op"]) != 'NOP']
    for (o, s, h, c), ops in sorted(norm.items()):
        if c == 1 and (o, s, h, 0) in norm:
            print('\t'.join([build, OP[o], SY[s], SH[h], 'F == Q to the operation (but NOPs)' if ops == norm[(o, s, h, 0)]
                              else 'F differs']))


def producer(path, build):
    """For each kernel, the producer's release sites (a MEMBAR, then within 64 instructions and no jump the flag's STS,
    STG or ATOMS) and whether the release's store waits on its access's completion: the LDTM.x16's write scoreboard
    (op st) or that of the FENCE.VIEW.ASYNC.T that wait::st compiles to (ops ld and mma), set after the access."""
    for name, code in sorted(parse(path).items()):
        m = re.match(r'_Z2kcILi(\d)ELi(\d)ELi(\d)ELi(\d)EEv7CParams', name)
        if not m:
            continue
        o, s, h, c = map(int, m.groups())
        rb = [i for i, x in enumerate(code) if re.search(r'BAR\.SYNC\S* 0x1, 0x40', x["op"])][0]
        out = []
        for k in range(rb, len(code)):
            if not opname(code[k]["op"]).startswith('MEMBAR'):
                continue
            j = next((j for j in range(k + 1, min(k + 65, len(code))) if is_jump(code[j]["op"]) or
                      opname(code[j]["op"]).startswith(('STS', 'STG', 'ATOMS'))), None)
            if j is None or is_jump(code[j]["op"]) or (out and out[-1][1] == j):
                continue
            # the producer's access: the last LDTM.x16 (op st) or STTM.x16 (ops ld, mma) before the MEMBAR
            acc = 'LDTM.x16' if o == 1 else 'STTM.x16'
            a = next((x for x in range(k - 1, rb, -1) if opname(code[x]["op"]).startswith(acc)), None)
            if a is None:
                out.append(('%04x' % code[j]["addr"], j, 'no access before the release'))
                continue
            if o == 1:
                sb, lo = code[a]["wr"], a + 1
            else:
                f = next((x for x in range(a + 1, k) if opname(code[x]["op"]).startswith('FENCE.VIEW.ASYNC.T')), None)
                sb, lo = (code[f]["wr"], f + 1) if f is not None else (None, a + 1)
            w = next((x for x in range(lo, j + 1) if sb is not None and waits_on(code[x], sb)), None)
            out.append(('%04x' % code[j]["addr"], j, 'waited by %s@%04x' % (opname(code[w]["op"]), code[w]["addr"])
                        if w is not None else 'NOT waited (completion SB%s)' % sb))
        print('\t'.join([build, OP[o], SY[s], SH[h], CP[c]] + ['%s %s' % (x[0], x[2]) for x in out]))


if __name__ == '__main__':
    if sys.argv[1] == '--producer':
        producer(sys.argv[2], sys.argv[3])
        sys.exit(0)
    if sys.argv[1] == '--fq':
        f_vs_q(sys.argv[2], sys.argv[3])
        sys.exit(0)
    if sys.argv[1] == '--summary':
        summary(sys.argv[2:])
        sys.exit(0)
    if sys.argv[1] == '--excerpt':
        excerpt(sys.argv[2], sys.argv[3], sys.argv[4:])
        sys.exit(0)
    funcs = parse(sys.argv[1])
    build = sys.argv[2] if len(sys.argv) > 2 else sys.argv[1]
    print('\t'.join(['build', 'op', 'sy', 'sh', 'cp', 'op_instr', 'position', 'flag_loads', 'every_load_waited',
                     'waits', 'op_straight_after_load', 'op_waits_on']))
    rows = []
    for name, code in funcs.items():
        m = re.match(r'_Z2kcILi(\d)ELi(\d)ELi(\d)ELi(\d)EEv7CParams', name)
        if not m:
            continue
        o, s, h, c = map(int, m.groups())
        r = audit_kernel(code, o)
        rows.append([build, OP[o], SY[s], SH[h], CP[c]] + (r or ['NO RENDEZVOUS'] + [''] * 6))
    for r in sorted(rows, key=lambda r: (list(OP.values()).index(r[1]), list(SY.values()).index(r[2]),
                                         list(SH.values()).index(r[3]), list(CP.values()).index(r[4]))):
        print('\t'.join(r))
