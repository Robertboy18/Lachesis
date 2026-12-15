"""The cta2-whole SASS audit of one arm against B, one toolchain. Read README.md first. Usage:
    python3 -I -B audit.py ARM arm.sass b.sass arm.ptxas.log b.ptxas.log > arm.audit

It compares static opcode counts of the arm's listing with B's (cuobjdump -sass, one function each) and reads ptxas's
-v lines. PASS needs every rule below; the first line is PASS or FAIL, then each rule with its counts.
- Nothing else changed (B, E, A, G1, CAL, G7, F, G8, G9): every opcode family of the kernel's work keeps B's count exactly on the
  paths a converged warp runs: the tcgen05 and TMA families (UTC*, UTMA*), every float and half family (F* but FENCE,
  H*: the softmax's FFMA2, FADD2, FMUL2, FMNMX3, FSEL and FSETP among them, each 32I form counted with its family),
  MUFU, LDTM, STTM, LDS, STS, STAS, LDG, STG, ATOM, ATOMS, ATOMG and RED, except CAL's own clock words (one LDG and
  four STG). Not counted, with their reasons: HFMA2 of the form `HFMA2 Rd, -RZ, RZ, a, b`, a
  constant move that reads no register (all 9 of B's and every arm's under 13.3.73); and work in collective fallback
  blocks after the function's last EXIT, ptxas's second copy of body code for a warp it cannot prove converged at an
  elect.sync (E, A, G1 and G4 under 13.3.73 hold 4 more UTMALDG there, while their bodies hold B's 10), reported.
  W's and G4's work counts are reported, not judged: their softmax compiles at fewer registers.
- The edits present: SYNCS opcodes with PHASECHK (an mbarrier wait's probe) grow by at least two per added wait
  loop, as T1450's E, A, G1 and G4 listings show under both toolchains (E and A 12, G1, G7 and F 26, G4 20, G8 and G9
  34; until HWCTA6 the bound was one per loop), and are B's exactly in W and CAL; MEMBAR.ALL.GPU grows by at least its
  fence sites, `.release.cluster` arrives and `fence.acq_rel.cluster`s (G1 13, G4 3, G7 13, F 13, G8 9, G9 9; T1448's,
  T1449's and T1450's listings lower each to a MEMBAR.ALL.CTA and a MEMBAR.ALL.GPU, exactly one per site in T1450's
  G1 and G4), the difference from the sites reported (a shared fence shows as fewer than G1's 13), and every MEMBAR
  count is B's exactly in E, A, W and CAL; CCTL.IVALL, the `.acquire.cluster` waits' invalidate (two per wait loop in
  T1450's A, G1 and G4 listings under both toolchains) and each `fence.acq_rel.cluster`'s (one, T1449), grows by at
  least two per added `.acquire.cluster` wait loop and one per fence (A, G1 and G4 26; G7 and F 39; G8 and G9 35), so
  a G1 listing fails G7's, G8's and G9's rule, and is B's exactly in E, W and CAL; remote arrives (SYNCS.ARRIVE* .RED, one per relay in T1450's G1 and G4
  listings) grow by at least the arm's relay arrive sites (G1, G7, G8 and G9 13, G4 3) and are B's exactly in the
  others, F among them: its fences relay nothing.
- The setmaxnreg plan is the arm's and is met: the softmax asks the arm's planned count (192, or 128 in W and G4), and
  at the entry count ptxas chose (ptxas -v; B's is 128), the registers the four warps released to 48 and the four to 80
  free cover what the eight softmax warps ask (the USETMAXREG immediates), since a
  CTA's .inc takes only what its .dec released (S:46441-46451); else the softmax's .inc never returns. Spill bytes are
  reported, not judged: a spill an edit causes is part of its price.
"""
import collections, re, sys

INSN = re.compile(r"/\*[0-9a-f]{4,}\*/\s+(?:@!?U?P[T0-9]+\s+)?([A-Z][A-Z0-9_.]*)")
WORK = {"MUFU", "LDTM", "STTM", "LDS", "STS", "STAS", "LDG", "STG", "ATOM", "ATOMS", "ATOMG", "RED"}
WORK_PREFIX = ("UTC", "UTMA", "F", "H")  # tcgen05, TMA, every float family (FFMA2, FMNMX3, FSEL, ...), half
NOT_WORK = {"FENCE"}
# per arm: added wait probes (two per wait loop), added fence sites, added CCTL (two per .acquire.cluster wait loop,
# one per fence.acq_rel.cluster), added relay arrive sites, allowed work deltas
EXPECT = {
    "B": (0, 0, 0, 0, {}),
    "E": (12, 0, 0, 0, {}),
    "A": (12, 0, 26, 0, {}),
    "G1": (26, 13, 26, 13, {}),
    "W": (0, 0, 0, 0, {}),
    "G4": (20, 3, 26, 3, {}),
    "CAL": (0, 0, 0, 0, {"LDG": (1, 1), "STG": (4, 4)}),
    "G7": (26, 13, 39, 13, {}),
    "F": (26, 13, 39, 0, {}),
    "G8": (34, 9, 35, 13, {}),
    "G9": (34, 9, 35, 13, {}),
}


def family(op, text):
    """The work family an instruction counts in, or None. `HFMA2 Rd, -RZ, RZ, a, b` writes the packed constant (a, b)
    and reads no register: ptxas's constant move on the FMA pipe (every HFMA2 in B and the arms is one, among them the
    expect_tx byte counts), so it is not work."""
    f = op.split(".")[0]
    f = f[:-3] if f.endswith("32I") else f  # FFMA32I counts as FFMA
    if f == "HFMA2" and re.search(r"HFMA2[.A-Z0-9_]*\s+R\d+,\s*-RZ,\s*RZ,", text):
        return None
    return f if (f in WORK or f.startswith(WORK_PREFIX)) and f not in NOT_WORK else None


def opcodes(path):
    """All opcodes; the work families on the paths a converged warp runs (the body up to the function's last
    unpredicated EXIT, and the out-of-line blocks after it but the collective ones); the work families in collective
    fallback blocks (an out-of-line block, between unpredicated BRA or EXIT instructions, holding WARPSYNC.COLLECTIVE:
    ptxas's path for an elect.sync it cannot prove the warp reaches converged, a second copy of code the body holds);
    and the setmaxnreg immediates (USETMAXREG .DEALLOC and .TRY_ALLOC)."""
    full = collections.Counter()
    functions = 0
    insns = []
    for line in open(path, errors="replace"):
        if line.strip().startswith("Function :"):
            functions += 1
        m = INSN.search(line)
        if m:
            full[m.group(1)] += 1
            insns.append((m.group(1), line, "@" in line.split("*/", 1)[1].split(m.group(1))[0]))
    if functions != 1:
        raise SystemExit(f"audit.py: {path} holds {functions} functions, not 1")
    last = max((i for i, (op, _, pred) in enumerate(insns) if op == "EXIT" and not pred), default=len(insns) - 1)
    blocks, block = [], []
    for op, line, pred in insns[last + 1:]:
        block.append((op, line))
        if op in ("EXIT", "BRA") and not pred:
            blocks.append(block)
            block = []
    blocks.append(block)
    work, fallback = collections.Counter(), collections.Counter()
    for op, line, _ in insns[: last + 1]:
        f = family(op, line)
        if f:
            work[f] += 1
    for b in blocks:
        collective = any(op.startswith("WARPSYNC") and "COLLECTIVE" in op for op, _ in b)
        for op, line in b:
            f = family(op, line)
            if f:
                (fallback if collective else work)[f] += 1
    plan = {"DEALLOC": set(), "TRY_ALLOC": set()}
    for op, line, _ in insns:
        if op.startswith("USETMAXREG"):
            kind = "DEALLOC" if ".DEALLOC" in op else "TRY_ALLOC" if ".TRY_ALLOC" in op else None
            imm = re.findall(r"0x[0-9a-f]+", line.split("*/", 1)[1].split(";")[0])
            if kind and imm:
                plan[kind].add(int(imm[-1], 16))
    return full, work, fallback, plan


def spills(path):
    text = open(path, errors="replace").read()
    regs = [int(x) for x in re.findall(r"Used (\d+) registers", text)]
    st = [int(x) for x in re.findall(r"(\d+) bytes spill stores", text)]
    ld = [int(x) for x in re.findall(r"(\d+) bytes spill loads", text)]
    return (max(regs) if regs else None), sum(st), sum(ld)


def main(arm, sass, base_sass, log, base_log):
    if arm not in EXPECT:
        raise SystemExit(f"audit.py: unknown arm {arm}")
    waits, releases, cctl_more, relays, allowed = EXPECT[arm]
    full, fam, fall, plan = opcodes(sass)
    bfull, bfam, bfall, _ = opcodes(base_sass)
    lines, ok = [], True

    def rule(good, text):
        nonlocal ok
        ok &= good
        lines.append(f"{'ok  ' if good else 'FAIL'} {text}")

    judged = arm not in ("W", "G4")
    for f in sorted(set(fam) | set(bfam)):
        delta = fam[f] - bfam[f]
        lo, hi = allowed.get(f, (0, 0))
        good = delta >= lo and (hi is None or delta <= hi)
        if judged:
            rule(good, f"work family {f}: {bfam[f]} in B, {fam[f]} here (allowed change {lo}..{'any' if hi is None else hi})")
        elif delta:
            lines.append(f"note work family {f}: {bfam[f]} in B, {fam[f]} here (reported, not judged)")

    def count(counter, pred):
        return sum(n for op, n in counter.items() if pred(op))

    phase = lambda op: op.startswith("SYNCS") and "PHASECHK" in op
    pw, bpw = count(full, phase), count(bfull, phase)
    rule(pw - bpw >= waits if waits else pw == bpw,
         f"mbarrier wait probes (SYNCS.*PHASECHK*): {bpw} in B, {pw} here, "
         f"{'at least ' + str(waits) + ' more' if waits else 'unchanged'} expected")
    membar = lambda op: op.startswith("MEMBAR")
    gpu = lambda op: op == "MEMBAR.ALL.GPU"
    m, bm, g, bg = count(full, membar), count(bfull, membar), count(full, gpu), count(bfull, gpu)
    rule(g - bg >= releases if releases else m == bm,
         f"MEMBAR: {bm} in B ({bg} .ALL.GPU), {m} here ({g} .ALL.GPU); "
         f"{'at least ' + str(releases) + ' more .ALL.GPU' if releases else 'unchanged'} expected"
         + (f"; {g - bg - releases:+d} against the arm's {releases} fence sites (reported)" if releases else ""))
    cctl = lambda op: op.startswith("CCTL")
    c, bc = count(full, cctl), count(bfull, cctl)
    rule(c - bc >= cctl_more if cctl_more else c == bc,
         f"CCTL: {bc} in B, {c} here ({'at least ' + str(cctl_more) + ' more' if cctl_more else 'unchanged'} "
         f"expected); spellings {sorted(op for op in full if cctl(op))}")
    remote = lambda op: op.startswith("SYNCS.ARRIVE") and ".RED" in op
    r, br = count(full, remote), count(bfull, remote)
    rule(r - br >= relays if relays else r == br,
         f"remote arrives (SYNCS.ARRIVE*.RED*): {br} in B, {r} here "
         f"({'at least ' + str(relays) + ' more' if relays else 'unchanged'} expected)")
    regs, st, ld = spills(log)
    bregs, bst, bld = spills(base_log)
    # the kernel's setmaxnreg plan: four warps release to 48 (K:260, 350, 836, 1704), four to 80 (K:6052), and the
    # eight softmax warps ask for `a` (K:1807); the CTA's pool holds only what the releases free, so the ask is met
    # only if 4 (R - 48) + 4 (R - 80) >= 8 (a - R) at the entry count R ptxas chose; else the softmax waits forever
    a = max(plan["TRY_ALLOC"]) if len(plan["TRY_ALLOC"]) == 1 else None
    ask = 128 if arm in ("W", "G4") else 192  # the arm's own plan for the softmax (edit.py)
    shaped = plan["DEALLOC"] == {48, 80} and a == ask
    met = shaped and regs is not None and 4 * (regs - 48) + 4 * (regs - 80) >= 8 * (a - regs)
    rule(met and (arm != "B" or regs == 128),
         f"setmaxnreg plan: entry {regs} registers (B {bregs}), releases to {sorted(plan['DEALLOC'])}, softmax asks "
         f"{sorted(plan['TRY_ALLOC'])} ({ask} planned): {'met' if met else 'NOT met'}; "
         f"spill stores {st} B, loads {ld} B (B: {bst}, {bld}; reported)")
    for f in sorted(set(fall) | set(bfall)):
        lines.append(f"note work family {f} in collective fallback blocks: {bfall[f]} in B, {fall[f]} here (reported: "
                     f"a second copy of body code, run only by a warp not converged at an elect.sync)")
    print("PASS" if ok else "FAIL")
    print(f"arm {arm}: {sum(full.values())} instructions (B {sum(bfull.values())})")
    print("\n".join(lines))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    if len(sys.argv) != 6:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
