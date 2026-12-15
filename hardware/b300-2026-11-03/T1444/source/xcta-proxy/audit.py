"""The xcta-proxy SASS check, on `cuobjdump -sass` of the cubin a row ran.
Usage: python3 -I -B audit.py FILE.sass DIR FENCE HAND MATCH FLOOD REL (run.sh's row numbers)

Shape: exactly one UBLKCP (the copy), and the actor's NEW stores are the function's STS.128 (the reset stores 8 bytes,
the flood and the flags 4). The actor's window is every instruction on a path from the copy to an STS.128 (DIR 0,
exit) or from an STS.128 to the copy (DIR 1, entry), stopping at either; the trial's end is any BAR or UCGABAR.
Order: exit: the copy dominates every STS.128; entry: no STS.128 is reachable from the copy before the trial's end.
Handoff (HAND 1): the window's waits are the actor's BACK waits (SYNCS.PHASECHK) and its arrives the GO arrive
(SYNCS.ARRIVE*); every path from the window's start to a BACK wait passes the GO arrive; in exit, every path from the
copy to the GO arrive passes `DEPBAR.LE SB0` (the `.read` wait); every path to the window's end passes a BACK wait
(outside MATCH) and the end waits on its answer: on every path from a wait to the end some instruction, the end
included, waits on the wait's write scoreboard. The peer's window runs from the other waits (GO) to the other arrives
(BACK); the BACK arrive waits on the GO wait's answer. REL 1: no MEMBAR, ERRBAR, CGAERRBAR or CCTL in the actor's
window unless it fences (FENCE 2), nor in the peer's unless it fences (FENCE 1); the windows' membars are listed in every
row. Clocks (`SR_CLOCK`): every path from the window's start to its end passes one; with the handoff, every path to the
GO arrive passes one (c0) and every path from a BACK wait to the end passes one that waits on its answer (c1). FLOOD 1:
an LDS outside the actor window lies on a loop, within a trial, holding eight or more 4-byte STS (the flood survived). Fences: FENCE.VIEW.ASYNC.* in the peer's window on every path
and after the GO wait's answer in FENCE 1, in the actor's window on every path and after the BACK wait's answer (and,
in exit, after the `.read` wait) in FENCE 2, nowhere in either window otherwise. A peer fence lowered with no
FENCE.VIEW.ASYNC is UNDECIDED (compare its window with bare's).
No-wait paths (HAND 0: the whole window; MATCH 1: the paths avoiding every wait and arrive, the delay arm): they must
reach the window's end and hold no MEMBAR, FENCE, BAR, UCGABAR, CCTL, ERRBAR, `DEPBAR.LE SB0`, SYNCS.PHASECHK or
SYNCS.ARRIVE; in HAND 0 the function has no remote arrive and no peer wait at all.
The listing's first line after the verdict, `actor_ops`, is the actor window's opcodes in order (run.sh compares rows).
Verdict: PASS, FAIL (a check failed) or UNDECIDED (the SASS does not have the expected shape: not one copy, no STS.128,
an indirect or unreadable branch, a call in a window, the window's end unreachable); exit 0, 1 or 3. The windows are listed.
Control words use the Volta-family layout of ../init-publication/audit.py (write barrier bits 46-48, read barrier
49-51, wait mask 52-57 of the second word), which T1415 used on sm_103."""
import re, sys

INSN = re.compile(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/')
CTRL = re.compile(r'\s*/\* (0x[0-9a-f]{16}) \*/\s*$')
GUARD = re.compile(r'^@!?U?P[T0-9]+\s+')
MEMBARS = ('MEMBAR', 'ERRBAR', 'CGAERRBAR', 'CCTL', 'SYNCS.CCTL')
NOWAIT = ('MEMBAR', 'FENCE', 'BAR.', 'UCGABAR', 'CCTL', 'SYNCS.CCTL', 'ERRBAR', 'CGAERRBAR', 'SYNCS.PHASECHK',
          'SYNCS.ARRIVE')


def parse(path):
    """The instructions of the first function: (addr, text, wb, rb, wait mask)."""
    ins, pend, seen = [], None, False
    for line in open(path):
        if re.match(r'\s*Function : ', line):
            if seen:
                break
            seen = True
            continue
        m = INSN.match(line)
        if m and seen:
            pend = (int(m.group(1), 16), ' '.join(m.group(2).split()))
            continue
        m = CTRL.match(line)
        if m and pend:
            hi = int(m.group(1), 16)
            ins.append(pend + ((hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 63))
            pend = None
    return ins


def op(text):
    return GUARD.sub('', text).split()[0]


def guarded(text):
    m = GUARD.match(text)
    return bool(m) and m.group(0).strip() not in ('@PT', '@UPT')


def successors(ins):
    """Instruction-level control flow; None if an indirect branch makes it unknown. A CALL continues after itself."""
    index = {a: i for i, (a, *_) in enumerate(ins)}
    succ = []
    for i, (_, text, *_) in enumerate(ins):
        o = op(text)
        nxt = [i + 1] if i + 1 < len(ins) else []
        if o.startswith(('BRX', 'JMX', 'JMP')):
            return None
        if o.startswith('CALL'):
            succ.append(nxt)
        elif o.startswith('BRA'):
            hexes = re.findall(r'0x[0-9a-f]+', text)
            target = index.get(int(hexes[-1], 16)) if hexes else None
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


def reach(starts, edges, stop):
    """Every instruction reachable from starts; one in stop is reached but not passed."""
    seen, todo = set(), list(starts)
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        if i not in stop:
            todo.extend(edges[i])
    return seen


def after(succ, starts):
    return [s for i in starts for s in succ[i]]


def dominates(t, s, succ):
    """Every path from the entry to s passes t."""
    return t == s or s not in reach([0], succ, {t}) - {t}


def passes(succ, starts, ends, through, bound):
    """Every path from starts to ends passes through (bound stops a path)."""
    r = reach(after(succ, starts), succ, set(through) | set(bound) | set(ends))
    return not any(e in r and e not in through for e in ends)


def between(succ, pred, starts, ends, bound):
    """The instructions on paths from starts to ends, neither included, a path stopping at bound."""
    stop = set(starts) | set(ends) | set(bound)
    fwd = reach(after(succ, starts), succ, stop)
    bwd = reach(after(pred, ends), pred, stop)
    return sorted((fwd & bwd) - set(starts) - set(ends)), fwd


def answered(ins, succ, waits, target, allwaits):
    """The waits whose answer target does not wait for on some path (none: answered)."""
    bad = []
    for k in waits:
        wb = ins[k][2]
        if wb == 7:
            continue
        waiters = {i for i, x in enumerate(ins) if x[4] >> wb & 1}
        r = reach(succ[k], succ, waiters | set(allwaits))
        if target in r and target not in waiters:
            bad.append(k)
    return bad


def show(ins, i):
    a, text, wb, rb, wait = ins[i]
    sb = lambda b: '-' if b == 7 else str(b)
    waits = ','.join(f'sb{b}' for b in range(6) if wait >> b & 1) or '-'
    return f'  {a:04x} {text:<64} wb{sb(wb)} rb{sb(rb)} waits[{waits}]'


def at(ins, xs):
    return ', '.join(f'{op(ins[i][1])}@{ins[i][0]:04x}' for i in xs)


def check(ins, succ, d, fence, hand, match, flood, rel, out):
    pred = [[] for _ in ins]
    for i, ss in enumerate(succ):
        for s in ss:
            pred[s].append(i)
    kind = lambda *p: [i for i, x in enumerate(ins) if op(x[1]).startswith(p)]
    copies, news = kind('UBLKCP'), [i for i, x in enumerate(ins) if op(x[1]) == 'STS.128']
    waits, arrives, fences = kind('SYNCS.PHASECHK'), kind('SYNCS.ARRIVE'), kind('FENCE.VIEW.ASYNC')
    bulkwaits = [i for i, x in enumerate(ins) if op(x[1]).startswith('DEPBAR') and 'SB0, 0x0' in x[1]]
    clocks = [i for i, x in enumerate(ins) if 'SR_CLOCK' in x[1]]
    membars = kind(*MEMBARS)
    ends = kind('BAR.', 'UCGABAR')
    if len(copies) != 1:
        return 'UNDECIDED', f'{len(copies)} UBLKCP, expected 1'
    if not news:
        return 'UNDECIDED', 'no STS.128 (the NEW stores)'
    c = copies[0]
    starts, finish = ([c], news) if d == 0 else (news, [c])
    window, fwd = between(succ, pred, starts, finish, ends)
    reached = [e for e in finish if e in fwd]
    if not reached:
        return 'UNDECIDED', "the window's end is not reachable from its start"
    w = set(window)
    out.append('actor_ops ' + ' '.join(op(ins[i][1]) for i in window))
    out.append(f"actor window ({len(window)} instructions, from {at(ins, starts[-1:])} to {at(ins, reached[:1])}):")
    out.extend(show(ins, i) for i in window)
    if any(op(ins[i][1]).startswith('CALL') for i in window):
        return 'UNDECIDED', 'a call in the actor window'
    problems, notes = [], []
    if d == 0 and not all(dominates(c, s, succ) for s in news):
        problems.append('an STS.128 not after the copy')
    if d == 1 and any(s in reach(succ[c], succ, {c} | set(ends)) for s in news):
        problems.append('an STS.128 after the copy within the trial')
    aw, aa, af = [i for i in waits if i in w], [i for i in arrives if i in w], [i for i in fences if i in w]
    pw, pa = [i for i in waits if i not in w], [i for i in arrives if i not in w]
    if hand:
        if not aw or not aa:
            return 'UNDECIDED', f'actor window waits [{at(ins, aw)}], arrives [{at(ins, aa)}]: the handoff not found'
        if not passes(succ, starts, aw, aa, ends):
            problems.append('a BACK wait not after the GO arrive')
        if d == 0:
            rw = [i for i in bulkwaits if i in w]
            if not rw or not passes(succ, starts, aa, rw, ends):
                problems.append('the GO arrive not after the .read wait (DEPBAR.LE SB0)')
        if not match and not passes(succ, starts, finish, aw, ends):
            problems.append('a path to the end passes no BACK wait')
        late = [k for e in reached for k in answered(ins, succ, aw, e, waits)]
        if late:
            problems.append(f"the end does not wait on the answer of {at(ins, late)}")
        if not pw or not pa:
            return 'UNDECIDED', f'peer waits [{at(ins, pw)}], arrives [{at(ins, pa)}]: the peer not found'
        peer, pfwd = between(succ, pred, pw, pa, ends)
        pf = [i for i in fences if i in set(peer)]
        out.append(f'peer window ({len(peer)} instructions, from {at(ins, pw)} to {at(ins, pa)}):')
        out.extend(show(ins, i) for i in peer)
        if not any(a in pfwd for a in pa):
            return 'UNDECIDED', "the peer's BACK arrive is not reachable from its GO wait"
        late = [k for a in pa for k in answered(ins, succ, pw, a, waits)]
        if late:
            problems.append(f"the BACK arrive does not wait on the GO answer of {at(ins, late)}")
        if fence == 1:
            if not pf:
                return 'UNDECIDED', 'the peer fence has no FENCE.VIEW.ASYNC: compare its window with bare_*'
            if not passes(succ, pw, pa, pf, ends):
                problems.append('a peer path to the BACK arrive passes no fence')
            late = [k for f in pf for k in answered(ins, succ, pw, f, waits)]
            if late:
                problems.append(f'a peer fence before the GO answer of {at(ins, late)}')
        elif pf:
            problems.append(f'a fence in the peer window: {at(ins, pf)}')
        if fence == 2:
            if not af or not passes(succ, starts, finish, af, ends):
                problems.append('an actor path to the end passes no fence')
            late = [k for f in af for k in answered(ins, succ, aw, f, waits)]
            if late:
                notes.append(f'actor fence issued before the BACK answer of {at(ins, late)} (it follows the writes)')
            if d == 0 and af and not passes(succ, starts, af, [i for i in bulkwaits if i in w], ends):
                problems.append('an actor fence before the .read wait')
        elif af:
            problems.append(f'a fence in the actor window: {at(ins, af)}')
    elif pw or pa:
        problems.append(f'a peer wait or remote arrive in a row without the handoff: {at(ins, pw + pa)}')
    cw, am = [i for i in clocks if i in w], [i for i in membars if i in w]
    if not passes(succ, starts, finish, cw, ends):
        problems.append('a path through the window reads no clock')
    if hand:
        if not passes(succ, starts, aa, cw, ends):
            problems.append('a path to the GO arrive reads no clock (c0)')
        c1 = [i for i in cw if not answered(ins, succ, aw, i, waits)]
        if not passes(succ, aw, finish, c1, ends):
            problems.append("a path from a BACK wait to the end reads no clock after the wait's answer (c1)")
        pm = [i for i in membars if i in set(peer)]
        notes.append(f'membars: actor [{at(ins, am)}], peer [{at(ins, pm)}]')
        if rel and fence != 2 and am:
            problems.append(f'a membar in the relaxed actor window: {at(ins, am)}')
        if rel and fence != 1 and pm:
            problems.append(f'a membar in the relaxed peer window: {at(ins, pm)}')
    if flood:
        loads = [i for i, x in enumerate(ins) if op(x[1]).startswith('LDS') and i not in w]
        best = 0
        for l in loads:
            loop = reach(succ[l], succ, set(ends)) & reach(pred[l], pred, set(ends))
            best = max(best, sum(1 for i in loop if op(ins[i][1]).startswith('STS')
                                 and not re.search(r'\.(64|128|U8|S8|U16|S16)', op(ins[i][1]))))
        if best < 8:
            problems.append(f'no flood loop: the best LDS loop holds {best} 4-byte STS')
        notes.append(f'flood loop {best} STS')
    if not hand or match:
        avoid = set(aw) | set(aa) if match else set()
        free, ffwd = between(succ, pred, starts, finish, set(ends) | avoid)
        if not any(e in ffwd for e in finish):
            problems.append('no path from start to end avoids the handoff (the delay or no-wait path is missing)')
        blocked = [i for i in free if op(ins[i][1]).startswith(NOWAIT) or i in bulkwaits]
        if blocked:
            problems.append(f'on the no-wait path: {at(ins, blocked)}')
        notes.append(f'no-wait path {len(free)} instructions')
    other = [i for i in window if op(ins[i][1]).startswith('DEPBAR') and i not in bulkwaits]
    if other:
        notes.append(f'other DEPBAR in the window: {at(ins, other)}')
    summary = f'{len(window)} in the actor window, waits [{at(ins, aw)}], fences [{at(ins, af)}], clocks {len(cw)}'
    return ('FAIL', '; '.join(problems)) if problems else ('PASS', '; '.join([summary] + notes))


def main():
    a = sys.argv[1:]
    if len(a) != 7 or a[1] not in ('0', '1') or a[2] not in ('0', '1', '2') or any(x not in ('0', '1') for x in a[3:]) \
            or (a[3] == '0' and '1' in (a[4], a[6])):
        sys.exit(__doc__.split('\n')[1])
    ins = parse(a[0])
    succ = successors(ins) if ins else None
    out = []
    if succ is None:
        verdict = ('UNDECIDED', 'no instructions, or an indirect branch')
    else:
        verdict = check(ins, succ, int(a[1]), int(a[2]), a[3] == '1', a[4] == '1', a[5] == '1', a[6] == '1', out)
    print(f'sass_check={verdict[0]} {verdict[1]}')
    print('\n'.join(out))
    sys.exit({'PASS': 0, 'FAIL': 1, 'UNDECIDED': 3}[verdict[0]])


main()
