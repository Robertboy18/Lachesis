#!/usr/bin/env python3
"""audit.py SASS...: for each row kernel k<ROW> of T1551's test.cu in each cuobjdump SASS file, list every mbarrier
arrive (SYNCS.ARRIVE) with the scoreboard its result register's write sets (bits 46-48 of the second word; 7 = none) and
the first later instruction, in address order up to the arrive's next STG, whose wait mask (bits 52-57) holds that
scoreboard: 'first wait' before the STG means the thread's next store issues only once the arrive has returned its state.
Also prints each arrive's next STG and the memory-ordering instructions (MEMBAR, FENCE, CCTL) between them."""
import re, sys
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
def ctl(hi): return (hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 0x3f
ROWS = ["Q", "QA", "QB", "CCA", "CCB", "CALA", "CALB"]
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        m = re.match(r"_Z1kILi(\d)EE", name)
        if not m: continue
        row = ROWS[int(m.group(1))]
        for a, (addr, txt, lo, hi) in enumerate(ins):
            if not re.search(r"SYNCS\.ARRIVE", txt) or re.match(r"@!?P\d+ ", txt): continue   # thread 0's predicated init arrive aside
            wr = ctl(hi)[0]
            s = next((k for k in range(a + 1, len(ins)) if re.match(r"(@!?P\d+ )?STG", ins[k][1])), None)
            w = next((k for k in range(a + 1, (s if s is not None else len(ins)) + 1) if wr != 7 and ctl(ins[k][3])[2] >> wr & 1), None)
            between = [ins[k][1].split()[0] for k in range(a + 1, s or a + 1) if re.match(r"(MEMBAR|FENCE|CCTL|SYNCS)", ins[k][1])]
            first = f"{ins[w][1]} @{ins[w][0]:04x}" if w is not None else "none up to the STG"
            print(f"{path.split('/')[-1]} {row}: {txt} @{addr:04x} wr_sb={wr} first wait: {first}; next STG: "
                  f"{ins[s][1] if s is not None else '-'} @{ins[s][0] if s is not None else 0:04x}; between: {'+'.join(between) or '-'}")
