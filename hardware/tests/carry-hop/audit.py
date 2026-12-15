"""The carry-hop SASS check, on `cuobjdump -sass` of the cubin a row ran.
Usage: python3 -I -B audit.py FILE.sass WAITS HOP MATCH

The fills are found by dominance, not layout: W0's four UBLKCP are those dominating four or more other UBLKCP (every
path to W1 passes W0), W1's the four W0's last dominates; any other copy is the hop's (q_bulk) or the peer's.
Producer (WAITS): the function has W0, W1 and the hop's copy (q_bulk, the only row without a UTCBAR whose hop
signals) and no other. On the paths from W0's last copy to W1's first, the waits must be exactly the try-waits the PTX
puts there: WAITS distinct SYNCS.PHASECHK address operands (1: EMPTY, or FULL in `observed`; 0: the delay rows), no
MEMBAR, FENCE, BAR, DEPBAR, ERRBAR, CCTL or cluster barrier, and no instruction waiting on a write scoreboard any W0
issue instruction (its copies and the nearest SYNCS.ARRIVE before them, its expect_tx) sets. Without MATCH, every
path must also pass that wait (removing the window's PHASECHKs cuts W0 off from W1); with MATCH=1 the delay arm's spin
path bypasses it by design. Read-scoreboard waits (a later instruction reusing W0's operand registers) are listed, not
failed: they wait for W0's issue, not its completion. A window wait written like one of the producer's waits after W1
(FULL2, FULL) is noted, not failed: equal text is equal address only if the register was not redefined. `-` skips the
producer (the cross-CTA rows: rank 0 issues no W1).
Hop (HOP): `after`: a SYNCS.PHASECHK dominates the hop's signal (every UTCBAR, or with none the copies outside W0 and
W1, q_bulk's) and every UTC*MMA; `before`: none dominates any UTCBAR (the early-commit calibrations); `none`: the
function has no UTCBAR (`observed`).
Verdict: PASS, FAIL (a check failed) or UNDECIDED (the SASS does not have the expected shape: the fills not four and
four, an indirect branch, a call between W0 and W1, W1 unreachable from W0); exit 0, 1 or 3. The window and the dominating waits are
listed. Control words use the Volta-family layout of ../init-publication/audit.py (write barrier bits 46-48, read
barrier 49-51, wait mask 52-57 of the second word), which T1415 used on sm_103."""
import re, sys

INSN = re.compile(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/')
CTRL = re.compile(r'\s*/\* (0x[0-9a-f]{16}) \*/\s*$')
GUARD = re.compile(r'^@!?U?P[T0-9]+\s+')
BLOCKERS = ('MEMBAR', 'FENCE', 'BAR.', 'DEPBAR', 'ERRBAR', 'CCTL', 'SYNCS.CCTL', 'UCGABAR', 'CGAERRBAR')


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
    """Instruction-level control flow; None if an indirect branch makes it unknown. A CALL (ptxas calls a subroutine for
    the producer's 64-bit `rem`) continues after itself; its callee, reached by no edge, ends at RET."""
    index = {a: i for i, (a, *_ ) in enumerate(ins)}
    succ = []
    for i, (_, text, *_ ) in enumerate(ins):
        o = op(text)
        nxt = [i + 1] if i + 1 < len(ins) else []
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


def reach(starts, edges, stop):
    seen, todo = set(), list(starts)
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        if i not in stop:
            todo.extend(edges[i])
    return seen


def dominates(t, s, succ):
    """Every path from the entry to s passes t."""
    return t == s or s not in reach([0], succ, {t}) - {t}


def address(text):
    m = re.search(r'\[[^\]]*\]', text)
    return m.group(0) if m else '?'


def show(ins, i):
    a, text, wb, rb, wait = ins[i]
    sb = lambda b: '-' if b == 7 else str(b)
    waits = ','.join(f'sb{b}' for b in range(6) if wait >> b & 1) or '-'
    return f'  {a:04x} {text:<60} wb{sb(wb)} rb{sb(rb)} waits[{waits}]'


def fills(succ, copies):
    """W0's and W1's copies, each in dominance order, or None."""
    over = {c: [d for d in copies if d != c and dominates(c, d, succ)] for c in copies}
    w0 = sorted((c for c in copies if len(over[c]) >= 4), key=lambda c: -len(over[c]))
    if len(w0) != 4:
        return None
    w1 = sorted(over[w0[-1]], key=lambda c: -len(over[c]))
    return (w0, w1) if len(w1) == 4 else None


def producer(ins, succ, copies, groups, expected, extra, match, out):
    if groups is None:
        return 'UNDECIDED', 'W0 and W1 are not four and four copies, W0 dominating W1'
    if len(copies) != 8 + extra:
        return 'UNDECIDED', f'{len(copies)} UBLKCP, expected {8 + extra}'
    w0, w1 = groups
    pred = [[] for _ in ins]
    for i, ss in enumerate(succ):
        for s in ss:
            pred[s].append(i)
    forward = reach(succ[w0[-1]], succ, set(w0) | {w1[0]})
    if w1[0] not in forward:
        return 'UNDECIDED', "W1's first copy is not reachable from W0's last"
    backward = reach(pred[w1[0]], pred, set(w0))
    window = sorted((forward & backward) - set(w0) - {w1[0]})
    issue = set(w0)
    for i in range(w0[0] - 1, max(-1, w0[0] - 17), -1):
        if op(ins[i][1]).startswith('SYNCS.ARRIVE'):
            issue.add(i)
            break
        if op(ins[i][1]).startswith(('BRA', 'EXIT')):
            break
    issueWb = {ins[i][2] for i in issue} - {7}
    issueRb = {ins[i][3] for i in issue} - {7}
    checks, held, reads, blockers, calls = [], [], [], [], []
    for i in window:
        o, wait = op(ins[i][1]), ins[i][4]
        if o.startswith('CALL'):
            calls.append(i)
        if o.startswith('SYNCS.PHASECHK'):
            checks.append(i)
        elif o.startswith(BLOCKERS):
            blockers.append(i)
        if any(wait >> b & 1 for b in issueWb):
            held.append(i)
        elif any(wait >> b & 1 for b in issueRb):
            reads.append(i)
    sites = sorted({address(ins[i][1]) for i in checks})
    out.append(f'producer: W0 copies at {", ".join(f"{ins[i][0]:04x}" for i in w0)}; W1 first copy at '
               f'{ins[w1[0]][0]:04x}; W0 issue write scoreboards {sorted(issueWb) or "none"}, read {sorted(issueRb) or "none"}')
    out.append(f'producer window ({len(window)} instructions on paths from W0 to W1):')
    out.extend(show(ins, i) for i in window)
    if calls:
        return 'UNDECIDED', 'a call between W0 and W1 at ' + ', '.join(f'{ins[i][0]:04x}' for i in calls)
    problems, notes = [], []
    if checks and not match and w1[0] in reach(succ[w0[-1]], succ, set(w0) | {w1[0]} | set(checks)):
        problems.append("a path from W0 to W1 passes no wait")
    later = {address(ins[i][1]) for i, x in enumerate(ins)
             if op(x[1]).startswith('SYNCS.PHASECHK') and i not in window and dominates(w1[-1], i, succ)}
    if not match and set(sites) & later:
        notes.append(f'window wait written like a wait after W1: {sorted(set(sites) & later)}')
    if len(sites) != expected:
        problems.append(f'{len(sites)} wait addresses {sites}, expected {expected}')
    if blockers:
        problems.append('blocking ' + ', '.join(f'{op(ins[i][1])}@{ins[i][0]:04x}' for i in blockers))
    if held:
        problems.append("waits on W0's write scoreboard at " + ', '.join(f'{ins[i][0]:04x}' for i in held))
    if reads:
        notes.append("operand-read waits on W0's copies at " + ', '.join(f'{ins[i][0]:04x}' for i in reads))
    out.append(f'waits after W1: {sorted(later)}')
    return ('FAIL', '; '.join(problems)) if problems else ('PASS', '; '.join([f'waits {sites or "none"}'] + notes))


def hop(ins, succ, copies, groups, kind, out):
    commits = [i for i, x in enumerate(ins) if op(x[1]).startswith('UTCBAR')]
    mmas = [i for i, x in enumerate(ins) if re.match(r'UTC\w*MMA', op(x[1]))]
    checks = [i for i, x in enumerate(ins) if op(x[1]).startswith('SYNCS.PHASECHK')]
    if kind == 'none':
        return ('PASS', 'no UTCBAR') if not commits else ('FAIL', f'{len(commits)} UTCBAR in a row without a hop')
    signals = commits or [c for c in copies if groups and c not in groups[0] + groups[1]]
    if not signals:
        return 'UNDECIDED', 'no UTCBAR and no hop copy'
    doms = {s: [t for t in checks if dominates(t, s, succ)] for s in signals + mmas}
    for s, ts in doms.items():
        out.append(f'hop: {ins[s][0]:04x} {ins[s][1]} dominated by '
                   + (', '.join(f'{ins[t][0]:04x} {address(ins[t][1])}' for t in ts) or 'no wait'))
    if kind == 'after':
        bad = [s for s, ts in doms.items() if not ts]
        return ('FAIL', 'not after a wait: ' + ', '.join(f'{ins[s][1]}@{ins[s][0]:04x}' for s in bad)) if bad else \
            ('PASS', f'{len(signals)} signal(s) and {len(mmas)} MMA(s) each after a wait')
    bad = [s for s in signals if doms[s]]
    return ('FAIL', 'commit after a wait: ' + ', '.join(f'{ins[s][0]:04x}' for s in bad)) if bad else \
        ('PASS', f'{len(signals)} commit(s) before any wait')


def main():
    if len(sys.argv) != 5 or sys.argv[2] not in ('0', '1', '-') or sys.argv[3] not in ('after', 'before', 'none') \
            or sys.argv[4] not in ('0', '1'):
        sys.exit(__doc__.split('\n')[1])
    ins = parse(sys.argv[1])
    succ = successors(ins) if ins else None
    out, verdicts = [], []
    if succ is None:
        verdicts.append(('UNDECIDED', 'no instructions, or an indirect branch'))
    else:
        copies = [i for i, x in enumerate(ins) if op(x[1]).startswith('UBLKCP')]
        groups = fills(succ, copies)
        commits = any(op(x[1]).startswith('UTCBAR') for x in ins)
        if sys.argv[2] != '-':
            extra = int(sys.argv[3] == 'after' and not commits)
            verdicts.append(producer(ins, succ, copies, groups, int(sys.argv[2]), extra, sys.argv[4] == '1', out))
        verdicts.append(hop(ins, succ, copies, groups, sys.argv[3], out))
    worst = next((v for v in ('FAIL', 'UNDECIDED') if any(x == v for x, _ in verdicts)), 'PASS')
    print(f'sass_check={worst} ' + ' | '.join(f'{v}: {why}' for v, why in verdicts))
    print('\n'.join(out))
    sys.exit({'PASS': 0, 'FAIL': 1, 'UNDECIDED': 3}[worst])


main()
