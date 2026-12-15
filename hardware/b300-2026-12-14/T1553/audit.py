#!/usr/bin/env python3
"""audit.py SASS...: for each mode kernel kern<MODE> of test.cu in each cuobjdump SASS file:
(1) every remote mbarrier arrive (SYNCS.ARRIVE*.RED*) with the last LDTM before it in address order, that LDTM's write
scoreboard (bits 46-48 of the second word; 7 = none), and the first instruction from the LDTM up to the arrive whose wait
mask (bits 52-57) holds it ('LDTM waited' means the arrive issues only once the load's data is in registers); also the
memory-ordering instructions (MEMBAR, FENCE, CCTL, CS2R clock reads) between them;
(2) every paired MMA (UTC*MMA.2CTA) whose nearest preceding SYNCS.PHASECHK is the leader's EMPTY wait (not a commit's),
with every opcode between that wait and the MMA. T1551's decoder (ctl), extended."""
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
MODES = ["Q", "F1", "F2", "C0", "C1", "P"]
ORD = re.compile(r"(@!?U?P\d+ )?(MEMBAR|FENCE|CCTL|CS2R R\d+, SR_CLOCK|NOP|ERRBAR|CGAERRBAR)")
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        m = re.match(r"_Z4kernILi(\d)EE", name)
        if not m: continue
        mode = MODES[int(m.group(1))]
        for a, (addr, txt, lo, hi) in enumerate(ins):
            if re.search(r"SYNCS\.ARRIVE\S*\.RED", txt):
                l = next((k for k in range(a - 1, -1, -1) if "LDTM" in ins[k][1]), None)
                if l is None: print(f"{path.split('/')[-1]} {mode}: arrive @{addr:04x} {txt}: no LDTM before"); continue
                wr = ctl(ins[l][3])[0]
                w = next((k for k in range(l + 1, a + 1) if wr != 7 and ctl(ins[k][3])[2] >> wr & 1), None)
                between = [ins[k][1].split(' ;')[0] for k in range(l + 1, a) if ORD.match(ins[k][1])]
                print(f"{path.split('/')[-1]} {mode}: arrive @{addr:04x} '{txt}' wait_mask={ctl(hi)[2]:06b}; last LDTM @{ins[l][0]:04x} "
                      f"wr_sb={wr}; LDTM waited: {('yes, by ' + ins[w][1] + ' @%04x' % ins[w][0]) if w is not None else 'NO'}; "
                      f"ordering between: {' + '.join(between) or '-'}")
            if re.search(r"UTC\w*MMA\.2CTA", txt):
                p = next((k for k in range(a - 1, -1, -1) if "SYNCS.PHASECHK" in ins[k][1] or "UTCBAR" in ins[k][1]), None)
                if p is None or "UTCBAR" in ins[p][1]: continue
                ops = [ins[k][1].split()[0] if not ins[k][1].startswith('@') else ' '.join(ins[k][1].split()[:2]) for k in range(p + 1, a)]
                print(f"{path.split('/')[-1]} {mode}: MMA @{addr:04x} after wait @{ins[p][0]:04x} '{ins[p][1]}': "
                      f"{len(ops)} instructions between: {' '.join(ops)}")
