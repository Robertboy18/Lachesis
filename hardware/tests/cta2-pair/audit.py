"""The cta2-pair SASS check, on `cuobjdump -sass` of the cubin a row runs.
Usage: python3 -I -B audit.py FILE.sass KEY=VALUE...   (the row's probe defines: PART and its row keys)
       python3 -I -B audit.py --ops FILE.sass          (probe's opcode sequence, one per line)

Every check is a statement about all paths of the instruction-level control flow (branch targets and fall-through, as
../fold-d69/audit.py builds it): "every path from X to Y passes Z" holds when Y is unreachable from X once the Z
instructions are cut; "some path from X to Y avoids Z" when it stays reachable. A guarded instruction counts as passed;
the listing marks it. Opcode families (B300 spellings in T662's, T936's and T1443's listings): the paired MMA
UTC*MMA (UTCHMMA.2CTA), the commit UTCBAR, tcgen05.st STTM, tcgen05.ld LDTM, tcgen05.wait::st FENCE.VIEW.ASYNC.T,
mbarrier arrives SYNCS.ARRIVE*, waits SYNCS.PHASECHK*, the cluster acquire's CCTL.IVALL, a release's MEMBAR, the clock
read CS2R, the allocator UTCATOMSWS (FIND_AND_SET allocates, AND frees), the cluster barrier UCGABAR* (with the
BAR.SYNC 0x0 fallback ptxas puts beside it for a launch without clusters, which a cluster launch never takes: as
compiled by ptxas 13.3 and 12.9 in this test's first preflight), the bulk refill UBLKCP.S.G. An absent family the row needs is UNDECIDED, never PASS. The paired allocation's own lowering holds an
mbarrier handshake (hardware/index/tcgen05-alloc.md:8): its SYNCS ops, between the entry and the first cluster barrier
(Parts 1, 3) or between the alloc and the next CTA barrier (Part 2), are dropped, and checks start at that barrier (the
one publishing the allocation). The spin's clock read is a CS2R of SR_CLOCK* (CS2R also zeroes registers, from SRZ).
PART 1: every path from the publishing cluster barrier or a commit to an MMA passes a wait; the MMAs come in eights, and every path from
the sixth of each eight to the seventh passes a wait (P2); the leader's waits are those reaching an MMA without passing
another wait: LACQ 1 every path from them to an MMA passes CCTL.IVALL, LACQ 0 some path passes no CCTL.IVALL and no
MEMBAR (no compiled acquire: the order is the hardware's). Writers: EARLY 0, 1, 2 every path STTM -> arrive passes
FENCE.VIEW.ASYNC.T; EARLY 3 some path avoids it. ARRSEM 1: every path STTM -> arrive passes a MEMBAR. An arrive's
uncovered stores are the STTMs it reaches before any wait or FENCE.VIEW.ASYNC.T: at most one (FA4's P1 arrive before
store 3) unless EARLY 1 (some arrive has 3 to 7: stores 0-2, and none more) or EARLY 2 (8 or more: the D stores, and
none 2 to 7), whose early arrive must reach them only through a CS2R (the spin survives).
PART 2 (from the publishing CTA barrier): TEAR 1 every path to the dealloc passes a wait, and every path to that wait
passes an arrive (the handshake: arrive on the peer, then wait); TEAR 2 every path to the dealloc passes UCGABAR; TEAR
3 and 4 some path to the dealloc passes no wait, no arrive and no UCGABAR, and in 3 every path to it passes the users'
later BAR while in 4 some path passes none; TEAR 5 some path to the dealloc passes no
wait (the follower's), every path to an MMA passes a wait (HS) and every path from an MMA to the dealloc passes one (MB);
TEAR 6 as 5 but every path to the dealloc passes a wait and every path from an MMA to an arrive passes one (the
leader's arrive on the follower's HS follows its last MB wait). HOLDER 1: in the function holder too, every path STTM ->
LDTM passes FENCE.VIEW.ASYNC.T (its read-back follows wait::st), and it has its allocating UTCATOMSWS. Every row: every path STTM -> LDTM passes FENCE.VIEW.ASYNC.T.
The Part 2 rerun's additions (README.md) are in no checked family and lie off the paths checked: the `live` counts (RED, and the holder's acquire LDG), the
timer gates (LDS, ISETP, a BRA over the timer read), the closing `bar.sync 3` (a BAR after every dealloc), the holder rows' wait for the holders (an acquire LDG polled in a loop, then `bar.sync 4`, before the teardown) and `.maxnreg`
spills (STL, LDL). Run over the first preflight's d_* listings with those instructions added (a scratch synthesis, not a
compile), every verdict held, and a copy with the dealloc moved before the handshake's wait FAILed.
PART 3: every path from a commit to an MMA passes a wait (READY, pre-arrived once for trial 0). Remote arrives are the SYNCS.ARRIVE
with .RED (the local arrive.expect_tx before the refill is not one). REFILL 1, 3: one UBLKCP.S.G, and every path from
the publishing cluster barrier or a remote arrive to it passes a wait (the loader's EMPTY wait follows its READY
arrive), and every path from
a commit to a remote arrive passes a wait (no issue-time signal); REFILL 2: one
UBLKCP.S.G, every path from the publishing cluster barrier to it passes a wait, and some path commit -> remote arrive
passes no wait (the GO signal
at issue time); REFILL 0: no UBLKCP.S.G.
Verdict on the first line: PASS, FAIL (a check failed) or UNDECIDED; exit 0, 1 or 3.
"""
import re, sys

INSN = re.compile(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/')
GUARD = re.compile(r'^@!?U?P[T0-9]+\s+')


def parse(path, name='probe'):
    """The instructions of one function (the HOLDER rows' cubin also holds `holder`): (addr, text)."""
    ins, seen = [], False
    for line in open(path):
        m = re.match(r'\s*Function : (\S+)', line)
        if m:
            seen = m.group(1) == name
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
    """Instruction-level control flow; None if an indirect branch makes it unknown. A CALL continues after itself (as
    ../carry-hop/audit.py takes it: ptxas calls trap stubs and 64-bit arithmetic); its callee, reached by no edge, ends
    at RET, and main() refuses a callee holding any opcode family it checks."""
    index = {a: i for i, (a, _) in enumerate(ins)}
    succ = []
    for i, (_, text) in enumerate(ins):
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
    if argv[1] == '--ops':
        try:
            for _, text in parse(argv[2]):
                print(op(text))
            sys.stdout.flush()
        except BrokenPipeError:  # a reader that stops early (cmp at the first difference) is not an error
            sys.stdout = None
        return 0
    path, defs = argv[1], dict(a.split('=', 1) for a in argv[2:])
    ins = parse(path)
    succ = successors(ins) if ins else None
    if succ is None:
        print('sass_check=UNDECIDED no function or an indirect branch')
        return 3
    texts = [t for _, t in ins]
    ops = [op(t) for t in texts]
    entry = len(ins)
    succ.append([0])  # a virtual entry instruction before the first
    where = lambda pred: {i for i, o in enumerate(ops) if pred(o)}
    mma = where(lambda o: re.match(r'UTC\w*MMA', o))
    commit = where(lambda o: o.startswith('UTCBAR'))
    sttm = where(lambda o: o.startswith('STTM'))
    ldtm = where(lambda o: o.startswith('LDTM'))
    waitst = where(lambda o: o == 'FENCE.VIEW.ASYNC.T')
    arrive = where(lambda o: o.startswith('SYNCS.ARRIVE'))
    remote = {i for i in arrive if '.RED' in ops[i]}
    wait = where(lambda o: o.startswith('SYNCS.PHASECHK'))
    cctl = where(lambda o: o == 'CCTL.IVALL')
    membar = where(lambda o: o.startswith('MEMBAR'))
    clock = {i for i in where(lambda o: o == 'CS2R') if 'SR_CLOCK' in texts[i]}
    alloc = where(lambda o: o.startswith('UTCATOMSWS') and 'FIND_AND_SET' in o)
    dealloc = where(lambda o: o.startswith('UTCATOMSWS') and '.AND' in o and 'FIND_AND_SET' not in o)
    # barrier.cluster lowers to UCGABAR_ARV and UCGABAR_WAIT behind a branch on a launch word (c[0x0][0x36c] == 1),
    # with BAR.SYNC 0x0 (the CTA barrier) as the other side, for a launch without clusters; every row launches
    # two-CTA clusters, so that fallback, the BAR.SYNC 0x0 within four instructions after a UCGABAR_WAIT, is part of
    # the cluster barrier: no path through it runs. The probe itself uses no barrier 0.
    cgabar = where(lambda o: o.startswith('UCGABAR'))
    waits_c = [i for i in cgabar if ops[i].startswith('UCGABAR_WAIT')]
    fallback = {i for i in where(lambda o: o.startswith('BAR.SYNC')) if re.search(r'BAR\.SYNC\S* 0x0\b', texts[i])
                and any(0 < i - w <= 4 for w in waits_c)}
    cgabar |= fallback
    refill = where(lambda o: o.startswith('UBLKCP.S.G'))
    fences = where(lambda o: o.startswith('FENCE'))
    bars = where(lambda o: o.startswith('BAR.'))
    checks, shape = [], []
    # The paired allocation's own lowering holds an mbarrier handshake (the leader waits on a hidden barrier that the
    # follower's acknowledgement completes: hardware/index/tcgen05-alloc.md:8). Its SYNCS ops are not the probe's: in
    # Parts 1 and 3 they precede the first cluster barrier (the one publishing the allocation), in Part 2 the CTA
    # barrier after the alloc. Drop them, and start the checks that would otherwise start at the entry there.
    part = defs.get('PART')
    if part == '2':
        gap = reach(alloc, succ, bars)
        start = gap & bars
    else:
        gap = reach({entry}, succ, cgabar)
        start = gap & cgabar
    hidden = (arrive | wait) & (gap - start)
    arrive, wait, remote = arrive - hidden, wait - hidden, remote - hidden
    index = {a: i for i, (a, _) in enumerate(ins)}
    family = re.compile(r'UTC|STTM|LDTM|SYNCS|FENCE|MEMBAR|CCTL|UBLK|UCGABAR|CS2R')
    for i, o in enumerate(ops):
        if o.startswith('CALL'):
            k = index.get(int(re.findall(r'0x[0-9a-f]+', texts[i])[-1], 16))
            while k is not None and k < len(ops) and not ops[k].startswith('RET'):
                if family.match(ops[k]):
                    shape.append(f'a callee at {ins[k][0]:04x} holds {ops[k]}')
                    break
                k += 1

    def need(name, s):
        if not s:
            shape.append(f'no {name}')

    def every(src, dst, cut, what):
        bad = reach(src, succ, cut) & dst
        checks.append((not bad, f'every path {what}' + (f' (missed at {", ".join(f"{ins[i][0]:04x}" for i in sorted(bad))})' if bad else '')))

    def some(src, dst, cut, what):
        checks.append((bool(reach(src, succ, cut) & dst), f'some path {what}'))

    if part == '1':
        for name, s in (('UTC*MMA', mma), ('UTCBAR', commit), ('STTM', sttm), ('LDTM', ldtm), ('SYNCS.ARRIVE', arrive),
                        ('SYNCS.PHASECHK', wait), ('FENCE.VIEW.ASYNC.T', waitst), ('UCGABAR', start)):
            need(name, s)
        if mma and len(mma) % 8:
            shape.append(f'{len(mma)} MMAs, not a multiple of 8')
        if not shape:
            every(start | commit, mma, wait, 'the publishing cluster barrier or a commit -> MMA passes a wait')
            order = sorted(mma)
            for k in range(5, len(order), 8):
                every({order[k]}, {order[k + 1]}, wait, f'MMA {k + 1} -> MMA {k + 2} passes a wait (P2)')
            leader = {w for w in wait if reach({w}, succ, wait) & mma}
            if not leader:
                shape.append('no wait reaches an MMA')
            elif defs['LACQ'] == '1':
                every(leader, mma, cctl, "leader's wait -> MMA passes CCTL.IVALL")
            else:
                some(leader, mma, cctl | membar, "leader's wait -> MMA passes no CCTL.IVALL and no MEMBAR")
            early = defs['EARLY']
            if early == '3':
                some(sttm, arrive, waitst, 'STTM -> arrive avoids FENCE.VIEW.ASYNC.T (the arrive before wait::st)')
            else:
                every(sttm, arrive, waitst, 'STTM -> arrive passes FENCE.VIEW.ASYNC.T (wait::st)')
            if defs['ARRSEM'] == '1':
                every(sttm, arrive, membar, 'STTM -> arrive passes a MEMBAR (the .release.cluster arrive)')
            # An arrive's uncovered stores: the STTMs it reaches before any wait or FENCE.VIEW.ASYNC.T. FA4's P1
            # arrive precedes store 3 (chunks 6-7, covered by P2), so one is the most a row without EARLY 1, 2 has.
            uncovered = {a: reach({a}, succ, wait | waitst) & sttm for a in arrive}
            most = max((len(u) for u in uncovered.values()), default=0)
            if early in ('1', '2'):
                # EARLY 1's early arrives precede the softmax stores 0-2 (3), EARLY 2's the correction's 8
                lo, hi = (3, 7) if early == '1' else (8, 10 ** 9)
                big = [a for a, u in uncovered.items() if lo <= len(u) <= hi]
                other = [a for a, u in uncovered.items() if len(u) > 1 and not lo <= len(u) <= hi]
                checks.append((bool(big) and not other, f'some arrive precedes {lo}{"-" + str(hi) if hi < 99 else "+"} '
                               f'stores before any wait or wait::st and no arrive precedes another count above one '
                               f'(the early arrive; counts: {sorted(len(u) for u in uncovered.values() if len(u) > 1)})'))
                for a in big:
                    every({a}, uncovered[a], clock, f'early arrive {ins[a][0]:04x} -> its stores passes CS2R (the spin)')
            else:
                checks.append((most <= 1, f'no arrive precedes more than one store before a wait or wait::st '
                               f'(most: {most})'))
        listed = mma | commit | sttm | arrive | wait | waitst | cctl | membar
    elif part == '2':
        for name, s in (('allocating UTCATOMSWS', alloc), ('freeing UTCATOMSWS', dealloc), ('STTM', sttm),
                        ('LDTM', ldtm), ('FENCE.VIEW.ASYNC.T', waitst)):
            need(name, s)
        tear = defs['TEAR']
        if tear in ('5', '6'):
            need('UTC*MMA', mma)
            need('UTCBAR', commit)
            need('SYNCS.PHASECHK', wait)
        if tear == '1':
            need('SYNCS.ARRIVE', arrive)
            need('SYNCS.PHASECHK', wait)
        if tear == '2':
            need('UCGABAR', cgabar)
        need('BAR after the alloc', start)
        if not shape:
            if tear == '1':
                every(start, dealloc, wait, 'publishing BAR -> dealloc passes a wait (on the own HS)')
                every(start, wait, arrive, 'publishing BAR -> that wait passes an arrive (on the peer HS)')
            elif tear == '2':
                every(start, dealloc, cgabar, 'publishing BAR -> dealloc passes UCGABAR (the cluster barrier)')
            elif tear in ('5', '6'):
                if tear == '5':
                    some(start, dealloc, wait, 'publishing BAR -> dealloc passes no wait (the follower frees at once)')
                else:
                    every(start, dealloc, wait, 'publishing BAR -> dealloc passes a wait (both sides wait on HS)')
                    every(mma, arrive, wait, "MMA -> arrive passes a wait (the leader arrives on the follower's HS "
                          "after its last MMA's MB)")
                every(start, mma, wait, "publishing BAR -> MMA passes a wait (the leader's HS wait)")
                every(mma, dealloc, wait, "MMA -> dealloc passes a wait (the leader's MB wait)")
            else:
                some(start, dealloc, wait | arrive | cgabar, 'publishing BAR -> dealloc passes no wait, arrive or '
                     'UCGABAR')
                later = bars - start  # the users' bar.sync 2
                if tear == '3':
                    every(start, dealloc, later, 'publishing BAR -> dealloc passes a later BAR (the users are done)')
                else:
                    some(start, dealloc, later, 'publishing BAR -> dealloc passes no later BAR (the users still run)')
            every(sttm, ldtm, waitst, 'STTM -> LDTM passes FENCE.VIEW.ASYNC.T (wait::st before the read-back)')
        listed = alloc | dealloc | arrive | wait | cgabar | start | mma | commit
        if defs.get('HOLDER') == '1':
            hins = parse(path, 'holder')
            hsucc = successors(hins) if hins else None
            hops = [op(t) for _, t in hins]
            hst = {i for i, o in enumerate(hops) if o.startswith('STTM')}
            hld = {i for i, o in enumerate(hops) if o.startswith('LDTM')}
            hws = {i for i, o in enumerate(hops) if o == 'FENCE.VIEW.ASYNC.T'}
            hal = {i for i, o in enumerate(hops) if o.startswith('UTCATOMSWS') and 'FIND_AND_SET' in o}
            if hsucc is None or not (hst and hld and hws and hal):
                shape.append('holder: no function, an indirect branch, or no STTM, LDTM, FENCE.VIEW.ASYNC.T or '
                             'allocating UTCATOMSWS')
            else:
                bad = reach(hst, hsucc, hws) & hld
                checks.append((not bad, 'holder: every path STTM -> LDTM passes FENCE.VIEW.ASYNC.T'))
    elif part == '3':
        for name, s in (('UTC*MMA', mma), ('UTCBAR', commit), ('SYNCS.PHASECHK', wait), ('LDTM', ldtm),
                        ('UCGABAR', start)):
            need(name, s)
        mode = defs['REFILL']
        if mode == '0':
            if refill:
                shape.append(f'{len(refill)} UBLKCP.S.G with REFILL 0')
        elif len(refill) != 1:
            shape.append(f'{len(refill)} UBLKCP.S.G, not one')
        need('remote SYNCS.ARRIVE (.RED)', remote)
        if not shape:
            every(commit, mma, wait, 'commit -> MMA passes a wait (READY)')
            if mode in ('1', '3'):
                every(start | remote, refill, wait, 'the publishing cluster barrier or a remote arrive -> refill passes a '
                      'wait (EMPTY)')
                every(commit, remote, wait, 'commit -> remote arrive passes a wait (no issue-time signal)')
            elif mode == '2':
                every(start, refill, wait, 'the publishing cluster barrier -> refill passes a wait (GO)')
                some(commit, remote, wait, 'commit -> remote arrive passes no wait (GO at issue time)')
        listed = mma | commit | refill | arrive | wait | cctl | membar
    else:
        print('sass_check=UNDECIDED no PART given')
        return 3
    if shape:
        verdict = 'UNDECIDED ' + '; '.join(shape)
    else:
        verdict = 'PASS' if all(ok for ok, _ in checks) else 'FAIL'
    print(f'sass_check={verdict}')
    for ok, text in checks:
        print(f'  {"ok  " if ok else "FAIL"} {text}')
    print('instructions (ordering and the ops checked):')
    for i in sorted(listed | fences | cctl | membar | ldtm):
        a, text = ins[i]
        print(f'  {a:04x} {text}' + ('   [guarded]' if guarded(text) else ''))
    return 0 if verdict == 'PASS' else 1 if verdict == 'FAIL' else 3


if __name__ == '__main__':
    sys.exit(main(sys.argv))
