#!/usr/bin/env python3
"""T1540: per kernel row, the order of the instructions that matter, from a cuobjdump -sass file.
Usage: audit.py test.sass   Prints, per row, the key instructions in program order (not their control bits)."""
import re, sys
ROWS = ["st_q", "st_nw", "mma_q", "mma_nw", "gl_q", "gl_late", "gl_late0", "rq_q", "rq_early", "st_q_m", "st_nw_m"]
KEY = re.compile(r"UTCATOMSWS|UVIRTCOUNT|UTCHMMA|UTCBAR|STTM|LDTM|FENCE\.VIEW\.ASYNC\.T|SYNCS\.PHASECHK|STG|LDG|CS2R|EXIT|DEPBAR|BAR\.SYNC")
fn = None
out = {}
for line in open(sys.argv[1]):
    m = re.search(r"Function : _Z5chainILi(\d+)EE", line)
    if m:
        fn = ROWS[int(m.group(1))]
        out[fn] = []
        continue
    if fn is None:
        continue
    m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;", line)
    if m and KEY.search(m.group(2)):
        out[fn].append(f"{m.group(1)} {m.group(2)}")
for r in ROWS:
    if r in out:
        ins = out[r]
        # keep from the grant's clock read to the end, compressed: the predecessor's part is after the last LDTM
        last_ldtm = max((i for i, s in enumerate(ins) if "LDTM" in s), default=0)
        print(f"== {r}")
        for s in ins[last_ldtm + 1:]:
            print("   ", s)
