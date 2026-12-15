#!/usr/bin/env python3
"""audit.py SASS...: for each question kernel of init-bulk/test.cu (kern<0,Q>, same; kern<2,Q>, other) in each cuobjdump
SASS file, the trial's init (the SYNCS.EXCH.64, or the STS.64 of the encoding with its FENCE.VIEW.ASYNC.S;
SYNCS.CCTL.IVALL, whose scoreboard then stands for it; the one followed within 40 instructions by the bulk copy's
UBLKCP), and whether the next instruction that hands the barrier on waits on that scoreboard: the arrive.expect_tx's
SYNCS.ARRIVE.TRANS64 (same) or BAR.SYNC 0x1 (other). `held`: ptxas orders the init before it (compiled order);
`not held`: no explicit wait, so the machine decides."""
import re, sys
for path in sys.argv[1:]:
    funcs, cur, pend = {}, None, None
    for line in open(path):
        m = re.search(r"Function : (\S+)", line)
        if m: cur = funcs.setdefault(m.group(1), []); pend = None; continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]+) \*/", line)
        if m and cur is not None: pend = [m.group(1), m.group(2), 0]; cur.append(pend); continue
        m = re.match(r"\s*/\* (0x[0-9a-f]+) \*/\s*$", line)
        if m and pend is not None: pend[2] = int(m.group(1), 16); pend = None
    for name, ins in sorted(funcs.items()):
        m = re.match(r"_Z4kernILi([02])ELi(\d+)E", name)
        if not m: continue
        tag = ("same" if m.group(1) == "0" else "other") + "_q" + m.group(2)
        for k, x in enumerate(ins):
            if not any("UBLKCP" in y[1] for y in ins[k + 1:k + 40]): continue
            if re.search(r"SYNCS\.EXCH\.64", x[1]): form, sbk = "EXCH", k
            elif re.search(r"STS\.64 \[R\d+\+URZ\]", x[1]) and any("SYNCS.CCTL.IVALL" in y[1] for y in ins[k + 1:k + 4]):
                form = "STS.64+IVALL"; sbk = next(j for j in range(k + 1, k + 4) if "SYNCS.CCTL.IVALL" in ins[j][1])
            else: continue
            sb = (ins[sbk][2] >> 46) & 7
            sig = re.compile(r"SYNCS\.ARRIVE\.TRANS64 RZ" if tag.startswith("same") else r"BAR\.SYNC(\.DEFER_BLOCKING)? 0x1,")
            j = next((j for j in range(sbk + 1, len(ins)) if sig.search(ins[j][1])), None)
            held = j is not None and sb != 7 and any((ins[i][2] >> 52) >> sb & 1 for i in range(sbk + 1, j + 1))
            print(f"{path.split('/')[-1]} {tag}: init {form} at {x[0]} (sb {sb}), {ins[j][1].split()[0] if j is not None else 'none'} at {ins[j][0] if j is not None else '-'}: {'held' if held else 'not held'}")
            break
