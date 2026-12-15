"""The fold-d69 SASS check, on `cuobjdump -sass` of the cubin a row runs.
Usage: python3 -I -B audit.py FILE.sass KEY=VALUE...   (the row's probe defines: PATTERN, OP, WAIT, WREL, RACQ, RFENCE,
QUEUE for A; PATTERN, BMODE for B)

Every check is a statement about all paths of the instruction-level control flow (branch targets and fall-through, as
../carry-hop/audit.py builds it): "every path from X to Y passes Z" holds when Y is unreachable from X once the Z
instructions are cut; "some path from X to Y avoids Z" when it stays reachable. A guarded instruction counts as passed
(ptxas guards an acquire's CCTL.IVALL with its loop's exit predicate); the listing marks it.
A (cross-CTA): writer ops are UBLKCP.G.S (the queue's and the line's bulk store) and UBLKRED (OP 2; T1419's B300
listing spells a bulk reduce UBLKRED.G.S.ADD.F32.RN); the flag store
is the STG.E.STRONG.GPU reachable from them; the poll is the LDG.E.STRONG.GPU from which a reader copy (UBLKCP.S.G, the
prime and the read) is reachable. WAIT 1: every path writer op -> flag store passes `DEPBAR.LE SBn, 0x0` (the bulk
group's full wait); 0: some path avoids it. WREL 1: every such path passes MEMBAR.(ALL|SC).(GPU|SYS) (the release), and
with WAIT 1 every path writer op -> that MEMBAR passes the DEPBAR (the release after the observed completion); 0:
some path passes no MEMBAR. RACQ 1: every path poll -> reader copy passes CCTL.IVALL (the acquire's invalidate after its
strong load); 0: some path avoids it. RFENCE 1: every path poll -> reader copy passes FENCE.VIEW.ASYNC.G, and with
RACQ 1 every path poll -> that fence passes CCTL.IVALL (the fence after the acquire); 0: some path
passes no FENCE.VIEW.ASYNC.G and no MEMBAR (else the row is compiler-ordered).
B (the tensor-map corner): the load is UTMALDG, the overwrite UBLKCP.G.S, the completion wait SYNCS.PHASECHK, the
slot's acquire UTMACCTL.IV. Every row: every path from the entry or from the load back to the load passes UTMACCTL.IV.
BMODE 1 (main): every path load -> overwrite passes FENCE.VIEW.ASYNC.G, and every path load -> that fence passes
SYNCS.PHASECHK (the wait, then the fence, then the overwrite). 2 (race): some path load -> overwrite passes no
PHASECHK, DEPBAR, FENCE or MEMBAR. 3 (pre): some path overwrite -> load passes none of those nor UTMACCTL. 4 (detect):
every path overwrite -> load passes DEPBAR.LE, FENCE.VIEW.ASYNC.G and UTMACCTL.IV, every path overwrite -> the fence
passes the DEPBAR, and every path overwrite -> UTMACCTL.IV passes the fence.
Shape (else UNDECIDED): A has QUEUE>0 plus one writer ops, two reader copies, a flag store and a poll; B one UTMALDG and
one UBLKCP.G.S; no indirect branch. Verdict on the first line: PASS, FAIL (a check failed) or UNDECIDED; exit 0, 1 or 3.
"""
import re, sys

INSN = re.compile(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/')
GUARD = re.compile(r'^@!?U?P[T0-9]+\s+')


def parse(path):
    """The instructions of the first function: (addr, text)."""
    ins, seen = [], False
    for line in open(path):
        if re.match(r'\s*Function : ', line):
            if seen:
                break
            seen = True
            continue
        m = INSN.match(line)
        if m and seen:
            ins.append((int(m.group(1), 16), ' '.join(m.group(2).split())))
    return ins


def op(text):
    return GUARD.sub('', text).split()[0]


def guarded(text):
    m = GUARD.match(text)
    return bool(m) and m.group(0).strip() not in ('@PT', '@UPT')


def successors(ins):
    """Instruction-level control flow; None if an indirect branch or a call makes it unknown."""
    index = {a: i for i, (a, _) in enumerate(ins)}
    succ = []
    for i, (_, text) in enumerate(ins):
        o = op(text)
        nxt = [i + 1] if i + 1 < len(ins) else []
        if o.startswith(('BRX', 'JMX', 'JMP', 'CALL')):
            return None
        if o.startswith('BRA'):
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
    """Instructions reachable from starts (the starts' own successors, not the starts themselves unless re-entered),
    not continuing through a cut instruction."""
    seen, todo = set(), [s for i in starts for s in edges[i]]
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        if i not in cut:
            todo.extend(edges[i])
    return seen


def main(argv):
    path, defs = argv[1], dict(a.split('=', 1) for a in argv[2:])
    ins = parse(path)
    succ = successors(ins) if ins else None
    if succ is None:
        print('sass_check=UNDECIDED no function or an indirect branch or call')
        return 3
    texts = [t for _, t in ins]
    ops = [op(t) for t in texts]
    where = lambda pred: {i for i, o in enumerate(ops) if pred(o, texts[i])}
    depbar = where(lambda o, t: o == 'DEPBAR.LE' and re.search(r'\bSB\d, 0x0$', t))
    membar = where(lambda o, t: o.startswith('MEMBAR'))
    release = where(lambda o, t: re.fullmatch(r'MEMBAR\.(ALL|SC)\.(GPU|SYS)', o))
    fence_g = where(lambda o, t: o == 'FENCE.VIEW.ASYNC.G')
    fences = where(lambda o, t: o.startswith('FENCE'))
    cctl = where(lambda o, t: o == 'CCTL.IVALL')
    phase = where(lambda o, t: o.startswith('SYNCS.PHASECHK'))
    tmacctl = where(lambda o, t: o == 'UTMACCTL.IV')
    checks, shape = [], []

    def every(src, dst, cut, what):
        bad = reach(src, succ, cut) & dst
        checks.append((not bad, f'every path {what}' + (f' (missed at {", ".join(f"{ins[i][0]:04x}" for i in sorted(bad))})' if bad else '')))

    def some(src, dst, cut, what):
        checks.append((bool(reach(src, succ, cut) & dst), f'some path {what}'))

    listed = set()
    if defs.get('PATTERN') == '1':
        writers = where(lambda o, t: o.startswith(('UBLKCP.G.S', 'UBLKRED')))
        copies = where(lambda o, t: o.startswith('UBLKCP.S.G'))
        flags = reach(writers, succ, set()) & where(lambda o, t: o == 'STG.E.STRONG.GPU')
        polls = {i for i in where(lambda o, t: o == 'LDG.E.STRONG.GPU') if reach({i}, succ, set()) & copies}
        want = (int(defs['QUEUE']) > 0) + 1
        if len(writers) != want:
            shape.append(f'{len(writers)} writer ops, not {want}')
        if len(copies) != 2:
            shape.append(f'{len(copies)} reader copies, not 2')
        if not flags or not polls:
            shape.append('no flag store reachable from the writer ops, or no poll reaching a reader copy')
        if not shape:
            w = 'writer op -> flag store'
            if defs['WAIT'] == '1':
                every(writers, flags, depbar, f'{w} passes DEPBAR.LE SBn, 0x0')
            else:
                some(writers, flags, depbar, f'{w} avoids DEPBAR.LE SBn, 0x0')
                some(flags, depbar, set(), 'flag store -> DEPBAR.LE SBn, 0x0 (the wait after the flag)')
            if defs['WREL'] == '1':
                every(writers, flags, release, f'{w} passes MEMBAR.(ALL|SC).(GPU|SYS)')
                if defs['WAIT'] == '1':
                    every(writers, release, depbar, 'writer op -> the release MEMBAR passes DEPBAR.LE SBn, 0x0')
            else:
                some(writers, flags, membar, f'{w} passes no MEMBAR')
            r = 'poll -> reader copy'
            if defs['RACQ'] == '1':
                every(polls, copies, cctl, f'{r} passes CCTL.IVALL')
            else:
                some(polls, copies, cctl, f'{r} avoids CCTL.IVALL')
            if defs['RFENCE'] == '1':
                every(polls, copies, fence_g, f'{r} passes FENCE.VIEW.ASYNC.G')
                if defs['RACQ'] == '1':
                    every(polls, fence_g, cctl, 'poll -> FENCE.VIEW.ASYNC.G passes CCTL.IVALL')
            else:
                some(polls, copies, fence_g | membar, f'{r} passes no FENCE.VIEW.ASYNC.G and no MEMBAR')
        listed = writers | copies | flags | polls
    elif defs.get('PATTERN') == '2':
        loads = where(lambda o, t: o.startswith('UTMALDG'))
        overwrites = where(lambda o, t: o.startswith('UBLKCP.G.S'))
        if len(loads) != 1 or len(overwrites) != 1:
            shape.append(f'{len(loads)} UTMALDG and {len(overwrites)} UBLKCP.G.S, not one each')
        if not shape:
            mode = defs['BMODE']
            entry = [len(ins)]
            succ.append([0])  # a virtual entry instruction before the first
            every(set(entry) | loads, loads, tmacctl, 'entry or load -> load passes UTMACCTL.IV (the acquire)')
            if mode == '1':
                every(loads, overwrites, fence_g, 'load -> overwrite passes FENCE.VIEW.ASYNC.G')
                every(loads, fence_g, phase, 'load -> FENCE.VIEW.ASYNC.G passes SYNCS.PHASECHK')
            elif mode == '2':
                some(loads, overwrites, phase | depbar | fences | membar, 'load -> overwrite passes no wait, fence or MEMBAR')
            elif mode == '3':
                some(overwrites, loads, phase | depbar | fences | membar | tmacctl,
                     'overwrite -> load passes no wait, fence, MEMBAR or UTMACCTL')
            else:
                every(overwrites, loads, depbar, 'overwrite -> load passes DEPBAR.LE SBn, 0x0')
                every(overwrites, loads, fence_g, 'overwrite -> load passes FENCE.VIEW.ASYNC.G')
                every(overwrites, loads, tmacctl, 'overwrite -> load passes UTMACCTL.IV')
                every(overwrites, fence_g, depbar, 'overwrite -> FENCE.VIEW.ASYNC.G passes DEPBAR.LE SBn, 0x0')
                every(overwrites, tmacctl, fence_g, 'overwrite -> UTMACCTL.IV passes FENCE.VIEW.ASYNC.G')
        listed = loads | overwrites
    else:
        print('sass_check=UNDECIDED no PATTERN given')
        return 3
    if shape:
        verdict = 'UNDECIDED ' + '; '.join(shape)
    else:
        verdict = 'PASS' if all(ok for ok, _ in checks) else 'FAIL'
    print(f'sass_check={verdict}')
    for ok, text in checks:
        print(f'  {"ok  " if ok else "FAIL"} {text}')
    print('instructions (ordering and the ops checked):')
    for i in sorted(listed | depbar | membar | fences | cctl | phase | tmacctl):
        a, text = ins[i]
        print(f'  {a:04x} {text}' + ('   [guarded]' if guarded(text) else ''))
    return 0 if verdict == 'PASS' else 1 if verdict == 'FAIL' else 3


if __name__ == '__main__':
    sys.exit(main(sys.argv))
