"""HWDEALLOC1's SASS check (README.md): usage sass.py listing.sass OP BARRIER CAL [BAR_ID], or sass.py listing.sass
opcodes (each instruction's guard and opcode, for diffing a row against its fenced pair)

OP is dealloc, alloc or relinquish; BARRIER bar, cluster or mbar; CAL 0 or 1 (the op placed on the wrong side, so the
expected order is reversed); BAR_ID the bar.sync under test (5, the probe's).

The order is decided on the paths of the `probe` function, not on addresses: edges are fall-through and branch targets
(BRA, BRA.U with a uniform predicate operand, a guarded BRA or EXIT falling through too); EXIT, RET, BPT and KILL end a
path; CALL falls through (ptxas's out-of-line trap calls), so an op or barrier outside the graph the entry reaches (in
a callee) leaves the row UNDECIDED, as does an indirect branch. A path keeps
the predicate values its branches took and drops the paths that contradict them: ptxas tests one predicate in two
branches (the cluster barrier's launch dispatch, and the waiting side's skip of the wait and of the op), and a path
taking one branch and not the other runs on no thread. A value is forgotten at any instruction naming the predicate
in its operands (a possible write), and all at a CALL or a write of PR.
A guarded barrier instruction (but the mbarrier's arrive) may arrive and never completes a wait: it counts as an
arrive in the alloc, relinquish and ldtm_wait checks and leaves its arm.
The op's lowering, from T1452's listings: dealloc a UTCATOMSWS whose opcode has .AND, alloc a UTCATOMSWS whose opcode
has FIND_AND_SET, relinquish UVIRTCOUNT.DEALLOC. The barrier's, each arm (a lowering one launch runs) both arrive and
wait unless said otherwise:
- bar: a BAR.SYNC with id BAR_ID.
- cluster: UCGABAR_ARV (arrive) and UCGABAR_WAIT (wait) on a cluster launch, and BAR.SYNC 0x0 on a launch without
  one; ptxas picks the arm by branching on a launch constant (c[0x0][0x36c] == 1 in the 12.9-13.3 listings).
- mbar: SYNCS.ARRIVE (arrive; guarded by the arriving side's predicate, as in the source) and, as the wait, a success
  edge: one taking a predicate true on a path where an unguarded SYNCS.PHASECHK set it and nothing wrote it since (the
  fall-through of `@!P BRA`, the target of `@P BRA`; the first try and the retry loop's).

- dealloc (the op after the barrier): kept iff no op is reachable from the entry once the waits are cut (every path to
  the op completes the barrier), and an op is reachable from each arm's waits (each arm orders it: `after`).
- alloc, relinquish (the op before the barrier): kept iff no op is reachable from an arrive and an arrive is reachable
  from every op. This assumes the op is not in a loop that also holds the barrier, true of probe.ptx.in by construction.
  `reconverge` says whether every path from the op to an arrive passes a WARPSYNC or BSYNC (the elected lane's branch
  closing before the warp arrives; needed for an mbarrier arrive by a lane other than the elected one).
- ldtm_wait: whether every path from each LDTM (a tcgen05.ld) to an arrive passes an instruction waiting on the LDTM's
  write scoreboard (wait mask bit, or DEPBAR.LE SBn, 0x0): `before` if so, `after` if a path reaches the arrive
  unwaited (ptxas deferred wait::ld past the barrier; the row then fails), `none` with no LDTM. Control words use the
  Volta-family layout of ../carry-hop/audit.py (write barrier bits 46-48, wait mask 52-57 of the second word).
- fences: each FENCE, MEMBAR or ERRBAR opcode with its count in the function (run.sh's .fencediff compares more).

Prints one verdict line (order kept or crossed, or UNDECIDED with the reason), then the instructions from the first
barrier or op to the last, filtered to synchronization, Tensor Memory and shared-memory operations. A crossing prints
a witness: the conditional branches of a shortest crossing path, address then T taken or F fall-through. Exit 0 when
the order is the one expected (kept, or crossed with CAL 1) and ldtm_wait is not `after`, 1 when not, 3 when
undecided. The predicate tracking does no arithmetic, so a path only a loop count rules out still reads crossed: check
the witness. mutate.py shows on real listings that each check can fail. It decides nothing about the hardware: the
reading is the README's.
"""
import re
import sys
from collections import Counter, deque

INSN = re.compile(r"\s*/\*([0-9a-f]{4,})\*/\s+(@!?U?P[T0-9]+\s+)?([A-Z][A-Z0-9_.]*)\s*([^;]*);\s*/\* (0x[0-9a-f]{16}) \*/")
CTRL = re.compile(r"\s*/\* (0x[0-9a-f]{16}) \*/\s*$")
PRED = re.compile(r"(?<![A-Z0-9_])U?P[0-6](?![0-9])")
TRACE = ("UTC", "UVIRTCOUNT", "ELECT", "VOTEU", "LDTM", "STTM", "LDS", "STS", "ATOMS", "BAR", "UCGABAR", "SYNCS",
         "WARPSYNC", "BSSY", "BSYNC", "FENCE", "MEMBAR", "ERRBAR", "DEPBAR", "CCTL", "CALL", "EXIT", "NANOSLEEP")


def parse(path):
    """The probe function's instructions: (addr, guard, opcode, operands, write scoreboard, wait mask)."""
    insns, pend, inside = [], None, False
    for line in open(path, encoding="utf-8", errors="replace"):
        if "Function :" in line:
            inside = line.split("Function :")[1].strip() == "probe"
            continue
        if not inside:
            continue
        m = INSN.match(line)
        if m:
            pend = (int(m.group(1), 16), (m.group(2) or "").strip(), m.group(3), " ".join(m.group(4).split()))
            continue
        m = CTRL.match(line)
        if m and pend:
            hi = int(m.group(1), 16)
            insns.append(pend + ((hi >> 46) & 7, (hi >> 52) & 63))
            pend = None
    return insns


def condition(guard, args):
    """A branch's predicate as (name, value when taken), None when unconditional or not one predicate."""
    preds = ([guard[1:]] if guard not in ("", "@PT") else []) + (
        [args.split(",")[0].strip()] if "," in args else [])
    if len(preds) != 1 or preds[0].lstrip("!") in ("PT", "UPT"):
        return None
    return preds[0].lstrip("!"), not preds[0].startswith("!")


def graph(insns):
    """Successors of each instruction as (index, predicate fact on that edge or None), the taken target first; None
    with an indirect branch."""
    index = {x[0]: i for i, x in enumerate(insns)}
    succ = []
    for i, (_, guard, op, args, _, _) in enumerate(insns):
        nxt = [i + 1] if i + 1 < len(insns) else []
        cond = condition(guard, args)
        if guard == "@!PT":
            succ.append([(j, None) for j in nxt])
        elif op.startswith(("BRX", "JMX", "JMP", "RTT")):
            return None
        elif op.startswith("BRA"):
            target = index.get(int(args.split(",")[-1].split()[0], 16))
            if target is None:
                return None
            conditional = guard not in ("", "@PT") or "," in args
            succ.append([(target, cond)] + [(j, cond and (cond[0], not cond[1])) for j in nxt if conditional])
        elif op.startswith(("EXIT", "RET", "BPT", "KILL")):
            succ.append([(j, cond and (cond[0], not cond[1])) for j in nxt] if guard not in ("", "@PT") else [])
        else:
            succ.append([(j, None) for j in nxt])
    return succ


def written(x):
    """The predicates an instruction may write (every one its operands name), or None for all of them."""
    _, _, op, args, _, _ = x
    if op.startswith(("BRA", "EXIT", "RET", "BPT", "KILL")):
        return frozenset()
    if op.startswith(("CALL", "R2P", "UR2UP")) or re.search(r"\bU?PR\b", args):
        return None
    return frozenset(PRED.findall(args))


def search(insns, succ, starts, cut=frozenset(), cut_success=False, success=None):
    """Breadth-first feasible states (index, facts) from starts ((index, fact) pairs or indices), not entering a cut
    instruction, each with the state it was reached from. A path carries the branch facts it took and drops an edge
    contradicting one; an unguarded SYNCS.PHASECHK marks its predicate (value "chk") until a write of it, and an edge
    taking that predicate true is a success edge: added to `success`, and not taken with cut_success."""
    parent, todo = {}, deque()
    for s, f in (x if isinstance(x, tuple) else (x, None) for x in starts):
        state = (s, frozenset([f] if f else ()))
        if s not in cut and state not in parent:
            parent[state] = None
            todo.append(state)
    while todo:
        state = todo.popleft()
        i, facts = state
        w = written(insns[i])
        facts = frozenset() if w is None else frozenset(f for f in facts if f[0] not in w)
        if insns[i][2].startswith("SYNCS.PHASECHK") and insns[i][1] in ("", "@PT"):
            facts |= {(insns[i][3].split(",")[0].strip(), "chk")}
        for j, f in succ[i]:
            if j in cut or (f and (f[0], not f[1]) in facts):
                continue
            if f and f[1] is True and (f[0], "chk") in facts:
                if success is not None:
                    success.add((i, j))
                if cut_success:
                    continue
            nxt = (j, facts | {f} if f else facts)
            if nxt not in parent:
                parent[nxt] = state
                todo.append(nxt)
    return parent


def reach(insns, succ, starts, cut=frozenset(), cut_success=False):
    """Instructions on feasible paths from starts (search's)."""
    return {i for i, _ in search(insns, succ, starts, cut, cut_success)}


def witness(insns, succ, parent, targets):
    """The conditional branches on a shortest searched path to a target: address, then T taken or F fall-through
    (`straight` with none)."""
    end = next((s for s in parent if s[0] in targets), None)
    path = []
    while end:
        path.append(end[0])
        end = parent[end]
    path.reverse()
    return " ".join(f"{insns[i][0]:04x}{'F' if j == i + 1 else 'T'}" for i, j in zip(path, path[1:])
                    if len(succ[i]) > 1) or "straight"


def after(succ, idxs):
    """The start states just after each given instruction."""
    return [e for i in idxs for e in succ[i]]


def main():
    if len(sys.argv) == 3 and sys.argv[2] == "opcodes":
        for _, guard, op, _, _, _ in parse(sys.argv[1]):
            print(f"{guard} {op}".strip())
        return 0
    if len(sys.argv) not in (5, 6):
        print(__doc__)
        return 2
    path, opname, barrier, cal = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4] == "1"
    bar_id = int(sys.argv[5]) if len(sys.argv) == 6 else 5
    insns = parse(path)
    if not insns:
        print(f"sass order=UNDECIDED no probe function in {path}")
        return 3
    succ = graph(insns)
    if succ is None:
        print("sass order=UNDECIDED an indirect branch")
        return 3
    is_after = opname == "dealloc"
    is_op = {"dealloc": lambda o: o.startswith("UTCATOMSWS") and ".AND" in o,
             "alloc": lambda o: o.startswith("UTCATOMSWS") and "FIND_AND_SET" in o,
             "relinquish": lambda o: o.startswith("UVIRTCOUNT.DEALLOC")}[opname]
    ops = [i for i, x in enumerate(insns) if is_op(x[2])]

    def bar_sync(x, ident, count=True):
        first = x[3].split(",")[0].strip()
        return (x[2].startswith("BAR.SYNC") and re.fullmatch(r"0x[0-9a-f]+", first) and int(first, 16) == ident
                and (count or "," not in x[3]))

    # Each arm: its name, arrives and waits (instructions); the mbarrier's waits are PHASECHK success edges instead.
    mbar = barrier == "mbar"
    if barrier == "bar":
        sync = [i for i, x in enumerate(insns) if bar_sync(x, bar_id)]
        arms = [("BAR.SYNC", sync, sync)]
    elif barrier == "cluster":
        arms = [("UCGABAR", [i for i, x in enumerate(insns) if x[2].startswith("UCGABAR_ARV")],
                 [i for i, x in enumerate(insns) if x[2].startswith("UCGABAR_WAIT")])]
        plain = [i for i, x in enumerate(insns) if bar_sync(x, 0, count=False)]
        arms += [("BAR.SYNC0", plain, plain)] if plain else []
    else:
        arms = [("SYNCS", [i for i, x in enumerate(insns) if x[2].startswith("SYNCS.ARRIVE")], [])]
    # A guarded barrier may arrive but completes no wait: it stays in arrive_any and leaves its arm.
    guarded = sorted({i for _, a, w in arms for i in set(a) | set(w)
                      if insns[i][1] not in ("", "@PT") and not insns[i][2].startswith("SYNCS.ARRIVE")})
    arrive_any = sorted({i for _, a, _ in arms for i in a})
    arms = [(n, [i for i in a if i not in guarded], [i for i in w if i not in guarded]) for n, a, w in arms]
    arrive = sorted({i for _, a, _ in arms for i in a})
    wait = sorted({i for _, _, w in arms for i in w})
    edges = set()
    search(insns, succ, [0], success=edges)
    graph_entry, todo = {0}, [0]
    while todo:
        for j, _ in succ[todo.pop()]:
            if j not in graph_entry:
                graph_entry.add(j)
                todo.append(j)
    edges = edges if mbar else set()
    head = (f"sass op={opname} barrier={barrier} cal={int(cal)} ops={len(ops)} "
            + " ".join(f"{n}:arrives={len(a)},waits={len(w) or len(edges)}" for n, a, w in arms)
            + f" guarded_barriers={len(guarded)}")
    checks = {i for i, x in enumerate(insns) if x[2].startswith("SYNCS.PHASECHK")}
    marked = set(ops) | set(arrive_any) | set(wait) | checks
    problem = ("no op lowering" if not ops else
               "an op or barrier outside the entry's graph (a callee?)" if marked - graph_entry else
               "no barrier lowering" if any(not a or not (w or mbar and checks) for _, a, w in arms) else "")
    if problem:
        seen = sorted({x[2] for x in insns if x[2].startswith(("UTC", "UVIRT", "BAR", "UCGABAR", "SYNCS"))})
        print(f"{head} order=UNDECIDED {problem}; lowered: {' '.join(seen)}")
        return 3

    if is_after:
        paths = search(insns, succ, [0], frozenset(wait), cut_success=mbar)
        crossed = sorted(set(ops) & {i for i, _ in paths})
        unordered = [n for n, _, w in arms
                     if not set(ops) & reach(insns, succ, after(succ, w) + [(j, None) for _, j in edges])]
        reconverge = "-"
    else:
        paths = search(insns, succ, after(succ, arrive_any))
        late = [i for i in ops if i in {j for j, _ in paths} or i in arrive_any]
        unreached = [i for i in ops if not set(arrive) & reach(insns, succ, after(succ, [i]))]
        crossed = sorted(set(late) | set(unreached))
        unordered = []
        sync = frozenset(i for i, x in enumerate(insns) if x[2].startswith(("WARPSYNC", "BSYNC")))
        reconverge = "yes" if not set(arrive) & reach(insns, succ, after(succ, ops), sync) else "no"
    order = "crossed" if crossed else f"UNDECIDED no op after {','.join(unordered)}" if unordered else "kept"

    loads = [i for i, x in enumerate(insns) if x[2].startswith("LDTM")]
    ldtm = "none" if not loads else "before"
    for i in loads:
        wb = insns[i][4]
        if wb == 7:
            ldtm = "unscoreboarded"
            break
        waits = frozenset(k for k, x in enumerate(insns) if k != i and (
            x[5] >> wb & 1 or (x[2].startswith("DEPBAR") and re.match(rf"SB{wb}, 0x0\b", x[3]))))
        if set(arrive_any) & reach(insns, succ, after(succ, [i]), waits):
            ldtm = "after"

    fences = Counter(x[2] for x in insns if x[2].startswith(("FENCE", "MEMBAR", "ERRBAR", "CGAERRBAR")))
    print(f"{head} order={order} reconverge={reconverge} ldtm_wait={ldtm} "
          f"crossing={','.join(f'{insns[i][0]:04x}' for i in crossed) or '-'} "
          f"witness={witness(insns, succ, paths, set(crossed)) if crossed else '-'} "
          f"fences={','.join(f'{k}:{v}' for k, v in sorted(fences.items())) or '-'}")
    marks = set(ops) | set(arrive_any) | set(wait) | {e[0] for e in edges}
    lo, hi = min(marks), max(marks)
    for i in range(max(lo - 6, 0), min(hi + 7, len(insns))):
        addr, guard, op, args, wb, mask = insns[i]
        if op.startswith(TRACE) or i in marks:
            tag = "OP " if i in ops else "BAR" if i in marks else "   "
            print(f"{tag} /*{addr:04x}*/ {guard:7s} {op} {args} wb={wb if wb != 7 else '-'} wait={mask:06b}")
    if ldtm == "unscoreboarded" or (unordered and not crossed):
        return 3
    return 0 if (order == "crossed") == cal and ldtm != "after" else 1

if __name__ == "__main__":
    sys.exit(main())
