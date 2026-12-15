#!/usr/bin/env python3
"""T1542: per kernel, from a cuobjdump -sass file. one<SP, PAIR, ORDER, NFIRST, HIT, CAL>: the measured pair (the
first two data accesses of the trial loop after the HIT prime, an LDG.E.STRONG.SM), the instructions between them, any
of which reads the first access's loaded registers (a wait on the load before the second access issues), and any
MEMBAR, FENCE or CCTL between them. In plant rows the planters write by atomic exchange (ATOM*), never counted, and a
generic one's predicated fallback store (`@!P ST` to the ATOM's address) is dropped too, so the measured pair must be
the only matching one (else AMBIGUOUS). mp<PG, FL, NF, AL>: the memory instructions, membars and barriers in order.
Usage: audit.py test.sass"""
import re, sys
SP, PAIR, ORDER, CAL = ["g", "s", "gen_g", "gen_s"], ["u64u32", "v4v2"], ["sl", "ls", "ss"], ["q_", "cal_alias_", "cal_plant_"]
FL = ["ra", "rx", "ff", "ffd"]
MEM = re.compile(r"^(@!?U?P\d+ )?(LDG|STG|LDS|STS|LD|ST)(\.[A-Z0-9.]+)?\s")
KEYMP = re.compile(r"\b(LDG|STG|LDS|STS|LD|ST|MEMBAR|FENCE|CCTL|BAR\.SYNC|NANOSLEEP)\b")
funcs, fn = {}, None
for line in open(sys.argv[1]):
    m = re.search(r"Function : _Z3oneILi(\d)ELi(\d)ELi(\d)ELi(\d)ELi(\d)ELi(\d)EE", line)
    if m:
        sp, pr, od, nf, hit, cal = (int(x) for x in m.groups())
        if sp in (1, 3) and hit:  # instantiated, never run (shared rows have no cache variant)
            fn = None; continue
        name = CAL[cal] + f"{SP[sp]}_{PAIR[pr]}_{ORDER[od]}_{'nfirst' if nf else 'wfirst'}" + ("" if sp in (1, 3) else "_hit" if hit else "_miss")
        fn = ("one", name, hit); funcs[fn] = []; continue
    m = re.search(r"Function : _Z2mpILi(\d)ELi(\d)ELi(\d)ELi(\d)EE", line)
    if m:
        pg, fl, nf, al = (int(x) for x in m.groups())
        name = ("q_mp_" if fl == 0 and not al else "cal_mp_") + ("alias_" if al else "") + ("g_" if pg else "s_") + FL[fl] + ("_nfirst" if nf else "_wfirst")
        fn = ("mp", name, 0); funcs[fn] = []; continue
    if line.lstrip().startswith("Function"):
        fn = None; continue
    m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;", line)
    if fn and m:
        funcs[fn].append((m.group(1), m.group(2)))

def regs(dst, width):
    n = int(dst[1:]); k = {"128": 4, "64": 2}.get(width, 1)
    return {f"R{n + i}" for i in range(k)}

for (kind, name, hit), ins in sorted(funcs.items(), key=lambda kv: kv[0][1]):
    print(f"== {name}")
    if kind == "mp":
        for a, s in ins:
            if KEYMP.search(s) and not s.startswith(("LDC", "LDL", "STL")):
                print(f"    {a} {s}")
        continue
    shared = "_s_" in name
    def kind_of(s):
        m = MEM.match(s)
        if not m: return None
        op = m.group(2) + (m.group(3) or "")
        if "STRONG" in op: return None  # the prime (ld.global.ca), the SS reread, the run-time zero (ld.volatile)
        if m.group(2) in ("LDS", "STS") and not shared: return None  # the planters' done words
        if re.search(r"\+0x2[0-9a-f]{4}\]", s): return None  # the done words (FLAGS, 130 KiB up) in shared rows
        return "L" if m.group(2).startswith("LD") else "S"
    bars = [i for i, (a, s) in enumerate(ins) if s.startswith("BAR.SYNC")]
    def fallback(i):  # a generic atom's shared-window fallback: `@!Pn ST... [addr]` right after `ATOM... Pn, ..., [addr]`
        m = re.match(r"@!(P\d+) ST\S* (\S+\]),", ins[i][1])
        if not m: return False
        prev = [s for _, s in ins[max(0, i - 32):i] if s.startswith("ATOM")]
        return bool(prev) and m.group(1) in prev[-1] and m.group(2) in prev[-1]
    acc = [(i, a, s, kind_of(s)) for i, (a, s) in enumerate(ins) if kind_of(s) and not fallback(i)]
    if shared and bars:  # drop the slots' initialization before the first barrier and the SS reread after the last
        acc = [x for x in acc if x[0] > bars[0] and not ("_ss_" in name and len(bars) > 1 and x[0] > bars[-1])]
    want = {"sl": "SL", "ls": "LS", "ss": "SS"}[re.search(r"_(sl|ls|ss)_", name).group(1)]
    pairs = [(x, y) for x, y in zip(acc, acc[1:]) if x[3] + y[3] == want]
    if not pairs:
        print("    pair not in the SASS (", "; ".join(x[2] for x in acc), "): FOLDED"); continue
    if len(pairs) > 1: print(f"    AMBIGUOUS: {len(pairs)} matching pairs; the first shown")
    pair = pairs[0]
    (i0, a0, s0, _), (i1, a1, s1, _) = pair
    between = [s for _, s in ins[i0 + 1:i1]]
    print(f"    {a0} {s0}\n    {a1} {s1}\n    between: {len(between)} instructions")
    fences = [s for s in between if re.search(r"MEMBAR|FENCE|CCTL|BAR\.", s)]
    if fences: print("    FENCE between:", fences)
    op0 = re.match(r"(?:@!?P\d+ )?(\S+)\s+(\S+)", s0)
    if op0.group(1).startswith("LD"):
        w = re.search(r"\.(128|64)\b", op0.group(1))
        dst = regs(op0.group(2).rstrip(","), w.group(1) if w else "")
        uses = [s for s in between + [s1] if any(re.search(rf"\b{r}\b", s.split(None, 1)[1] if " " in s else "") for r in dst)]
        print("    WAITS: reads the loaded registers before the store:" if uses else "    no read of the loaded registers before the store", uses if uses else "")
