#!/usr/bin/env python3
"""audit.py SASS...: for each kern<C,W,R> (T1476) and kst<OP,W,R> (T1477) in each cuobjdump SASS file, find the receiver's
question wait (the TRYWAIT that follows within 60 instructions (the poll row's loop sits between) the receiver's expect_tx arrive, SYNCS.ARRIVE.TRANS64 RZ
with a register count, and whose straight-line fall-through reaches the row's reader: UTCHMMA for mma, the bulk store
UBLKCP.G.S for bst, the first unpredicated LDS for ld (the negative mode's reads before it are predicated), ATOMS for atom; rank 0's own multicast wait, which reaches no reader first, and its
.acquire.cluster wait on free, lowered with CCTL.IVALL after the TRYWAIT, are skipped)
and report, for the instructions from the loop's exit to that reader:
  order: MEMBAR, CCTL, FENCE, DEPBAR, ERRBAR, BAR, WARPSYNC, NANOSLEEP and SYNCS instructions;
  mem:   memory instructions (LDG, LD, LDS, STS, ATOM*, RED*) other than the reader;
  sbw:   instructions whose control word waits on a scoreboard last set (in straight-line order) by a memory access
         other than the question wait (control bits from the second 64-bit word: write scoreboard bits 46-48, read
         scoreboard 49-51, wait mask 52-57; 7 = none).
and the wait's out-of-line retry loop (the target of the failing TRYWAIT's own `@!P BRA`, when it lies outside the
straight line): its instructions up to the unconditional BRA that ends it (ool=, allowed: YIELD, NOP, register moves, TRYWAIT, a plain
SYNCS.PHASECHK.TRANS64 probe, NANOSLEEP.SYNCS, predicated BRA) and that BRA's target, which must lie after the wait and
no later than the reader (rejoin=), so every exit of the wait reaches the audited window.
A clean row prints "clean". One line per kernel; with -x first, each line is followed by the instructions from the
wait to the reader."""
import re, sys
ORD = re.compile(r"\b(MEMBAR|CCTL|FENCE|DEPBAR|ERRBAR|BAR\.|SYNCS|WARPSYNC|NANOSLEEP)")
MEM = re.compile(r"^(@!?U?P\d+ )?(LDG|LD|LDS|STS|STG|ST|ATOMS|ATOMG|ATOM|REDG|RED|LDSM)\b")
def funcs(path):
    cur, name, pend = None, None, None
    for line in open(path):
        m = re.search(r"Function : (\S+)", line)
        if m:
            if name: yield name, cur
            name, cur, pend = m.group(1), [], None
            continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]+) \*/", line)
        if m and cur is not None:
            pend = [int(m.group(1), 16), m.group(2), int(m.group(3), 16), 0]; cur.append(pend); continue
        m = re.match(r"\s*/\* (0x[0-9a-f]+) \*/\s*$", line)
        if m and pend is not None: pend[3] = int(m.group(1), 16); pend = None
    if name: yield name, cur
OOL = {"YIELD", "NOP", "MOV", "IMAD.MOV.U32", "SYNCS.PHASECHK.TRANS64.TRYWAIT", "SYNCS.PHASECHK.TRANS64", "NANOSLEEP.SYNCS", "BRA"}
def ctl(hi): return (hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 0x3f
EXC = sys.argv[1:2] == ["-x"]
for path in sys.argv[1 + EXC:]:
    for name, ins in funcs(path):
        m = re.match(r"_Z(4kern|3kst)ILi(\d)ELi(\d)ELi(\d)E", name)
        if not m: continue
        C, W, R = map(int, m.groups()[1:])
        st = m.group(1) == "3kst"
        reader = ({0: r"^LDS\b", 1: r"^ATOMS\b"} if st else {0: r"^LDS\b", 1: r"UTCHMMA", 2: r"UBLKCP\.G\.S"})[R]   # loads: the first unpredicated one
        found = None
        for i, (a, t, lo, hi) in enumerate(ins):
            if "TRYWAIT" not in t: continue
            if i + 1 < len(ins) and "CCTL.IVALL" in ins[i + 1][1]: continue   # rank 0's .acquire.cluster wait on free
            if not any(re.search(r"SYNCS\.ARRIVE\.TRANS64 RZ, \[[^]]*\], R\d+", x[1]) for x in ins[max(0, i - 60):i]): continue
            win = []
            for k in range(i + 1, min(len(ins), i + 120)):
                if "TRYWAIT" in ins[k][1]: break
                if re.search(reader, ins[k][1]): found = (i, k); break
            if found: break
        cn, wn, rn = (["st", "red"][C], ["def", "acq", "rlx", "hnt", "rx"][W], ["ld", "atom"][R]) if st else ("gstmrw"[C], ["def", "acq", "rlx", "hnt"][W], ["ld", "mma", "bst"][R])
        tag = f"{path} C={cn} W={wn} R={rn}"
        if not found: print(f"{tag}: NO WAIT->READER PATH FOUND"); continue
        i, k = found
        setter = {}
        for j in range(0, k + 1):
            a, t, lo, hi = ins[j]
            wb, rb, wm = ctl(hi)
            if j > i:
                for b in range(6):
                    if wm >> b & 1 and b in setter:
                        sj = setter[b]
                        if sj != i and MEM.search(ins[sj][1]) and sj > i - 40:
                            win_sb = f"{a:#x} waits SB{b} of {ins[sj][0]:#x} {ins[sj][1]}"
                            setter.setdefault("hits", []).append(win_sb)
            if wb != 7: setter[wb] = j
            if rb != 7: setter[rb] = j
        order = [f"{x[0]:#x} {x[1]}" for x in ins[i + 1:k] if ORD.search(x[1])]
        mem = [f"{x[0]:#x} {x[1]}" for x in ins[i + 1:k] if MEM.search(x[1])]
        sbw = setter.get("hits", [])
        ool, oolbad = "", False
        wp = re.search(r"TRYWAIT (P\d+),", ins[i][1]).group(1)
        for j in range(i + 1, min(k, i + 10)):
            mb = re.match(r"^@!" + wp + r" BRA (0x[0-9a-f]+)$", ins[j][1])   # the failing wait's branch
            if not mb: continue
            tgt = int(mb.group(1), 16)
            if ins[i][0] <= tgt <= ins[k][0]: break
            at = {x[0]: n for n, x in enumerate(ins)}
            n, ops, rejoin = at.get(tgt), [], None
            while n is not None and n < len(ins) and len(ops) < 16:
                mu = re.match(r"^BRA (0x[0-9a-f]+)$", ins[n][1])
                if mu: rejoin = int(mu.group(1), 16); break
                ops.append(re.sub(r"^@!?P\d+ ", "", ins[n][1]).split()[0]); n += 1
            oolbad = rejoin is None or not (ins[i][0] < rejoin <= ins[k][0]) or any(o not in OOL for o in ops)
            ool = f"ool={'+'.join(ops)} rejoin={rejoin:#x} " if rejoin is not None else f"ool={'+'.join(ops)} rejoin=NONE "
            break
        bad = order or mem or sbw or oolbad
        print(f"{tag}: wait {ins[i][0]:#x} reader {ins[k][0]:#x} ({k - i} instr) {ool}" + ("clean" if not bad else f"order={order} mem={mem} sbw={sbw}" + (" OOL-BAD" if oolbad else "")))
        if EXC:
            for x in ins[i:k + 1]: print(f"    /*{x[0]:04x}*/ {x[1]} ;")
