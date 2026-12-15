#!/usr/bin/env python3
"""SASS audit for cross-phase (T1460): audit.py <cuobjdump -sass listing>.

For each probe kernel it reads, in address order, the key operations and checks:
  A  the data store (STG.E.STRONG.*, ST.E to the DSMEM word, or STS to the local word) is issued before the arrive on FULL
     in every shape but ql; release rows of remote kind have MEMBAR.ALL.CTA, MEMBAR.ALL.GPU, ERRBAR, CGAERRBAR between them,
     relaxed rows and local rows nothing; ql rows issue the arrive first.
  C  every acquiring wait on FULL (x_ rows) is followed by a CCTL.IVALL predicated on its answer and relaxed waits by none;
     C's data load follows the wait the shape names (phase 1 in q, p1, qr, ql, qa, after qa's SIG_C wait; phase 0 in d; before any wait in e).
Prints one line per row with PASS or FAIL and the reason, and the compact sequences with -v.
"""
import re, sys

SHAPES = ["q", "d", "p1", "e", "qr", "ql", "qa", "qb", "qc", "qf"]
KEY = re.compile(r"SYNCS\.\S+|MEMBAR\.\S+|ERRBAR|CGAERRBAR|CCTL\.\S+|\bSTG\.E\S*|\bST\.E\b|\bSTS\b|\bLDG\.E\S*|\bLDS\b")

def name(fn):
    m = re.match(r"_Z5probeILb(\d)ELb(\d)ELi(\d)ELb(\d)ELi(\d)EEv", fn)
    if not m: return None
    rem, sh, shape, rel, fl = map(int, m.groups())
    s = SHAPES[shape]
    cal = "cal" if (rel == 0 and s in ("q", "d", "p1", "qa", "qb", "qc")) else ""
    return ("x" if rem else "l") + f"_{s}{cal}_" + "gs"[sh] + f"_f{fl}", bool(rem), bool(sh), s, bool(rel)

def ops(chunk):
    out = []
    for line in chunk.splitlines():
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?);", line)
        if not m: continue
        ins = m.group(2).strip()
        k = KEY.search(ins)
        if k:
            arg = re.search(r"\[([^\]]*)\]", ins)
            out.append((int(m.group(1), 16), ins, k.group(0), arg.group(1) if arg else ""))
    return out

def audit(row, seq):
    nm, rem, shared, shape, rel = row
    # A's segment: from its wait on SIG_A ([..+0x8] TRYWAIT) to the next 64-bit result store (the end-of-loop bookkeeping)
    sig_a = [i for i, o in enumerate(seq) if "PHASECHK" in o[2] and o[3].endswith("+0x8")]
    if not sig_a: return "FAIL no SIG_A wait"
    a = seq[sig_a[-1] + 1:]
    a = a[:next((i for i, o in enumerate(a) if o[2].startswith("STG.E.64")), len(a))]
    kinds = []
    for o in a:
        if o[2].startswith("STG.E.STRONG") or o[2] == "STG.E" or o[2] == "ST.E" or (o[2] == "STS" and o[3].endswith("+0x18")): kinds.append("store")
        elif "ARRIVE" in o[2]: kinds.append("arrive")
        elif o[2].startswith("MEMBAR") or "ERRBAR" in o[2]: kinds.append(o[2])
    want = ["arrive", "store"] if shape == "ql" else (["store", "MEMBAR.ALL.CTA", "MEMBAR.ALL.GPU", "ERRBAR", "CGAERRBAR", "arrive"] if (rem and rel) else ["store", "arrive"])
    if kinds != want: return f"FAIL A {kinds} != {want}"
    # C's segment: from the first FULL wait ([R+URZ] TRYWAIT, no offset) to the store of its counters
    full = [i for i, o in enumerate(seq) if "PHASECHK" in o[2] and o[3].endswith("+URZ")]
    if len(full) < 2: return "FAIL C waits"
    load = [i for i, o in enumerate(seq) if (o[2].startswith("LDG") or (o[2] == "LDS" and o[3].endswith("+0x18")))]
    if len(load) != 1: return f"FAIL C loads {len(load)}"
    w0, w1, ld = full[0], full[1], load[0]
    if shape in ("qa", "qb", "qc", "qf"):  # C's one FULL wait (phase 1) comes first in the listing, then B's (phase 0); both acquire
        for k, w in enumerate((w0, w1)):
            iv = seq[w + 1][2] == "CCTL.IVALL" and seq[w + 1][1].startswith("@P")
            cluster = rem and not (shape != "qa" and k == 1)  # qb, qc, qf: B's phase-0 wait is .acquire.cta
            if cluster and not iv: return f"FAIL {shape} wait {k} lacks CCTL.IVALL"
            if not cluster and seq[w + 1][2] == "CCTL.IVALL": return f"FAIL {shape} wait {k} has CCTL.IVALL"
        # B's signal to C: qb's .release.cluster arrive drains (MEMBAR.ALL.CTA, MEMBAR.ALL.GPU, ERRBAR, CGAERRBAR) after B's
        # FULL arrive; qa's relaxed one follows B's FULL arrive directly
        sc = [i for i, o in enumerate(seq) if "ARRIVE" in o[2] and o[3].endswith("+0x28")]
        if len(sc) != 1: return f"FAIL {shape} SIG_C arrives {len(sc)}"
        before = [o[2] for o in seq[sc[0] - 5:sc[0]]]
        want = (["SYNCS.ARRIVE.TRANS64.A1T0", "MEMBAR.ALL.CTA", "MEMBAR.ALL.GPU", "ERRBAR", "CGAERRBAR"] if (shape != "qa" and rem)
                else ["SYNCS.ARRIVE.TRANS64.A1T0"])
        if before[-len(want):] != want: return f"FAIL {shape} B's arrives {before} (want ...{want})"
        sig_c = [i for i, o in enumerate(seq) if "PHASECHK" in o[2] and o[3].endswith("+0x28")]
        if not (len(sig_c) == 1 and sig_c[0] < w0 < ld < w1): return "FAIL qa order (SIG_C wait, FULL wait, load)"
        return "PASS"
    acq = {"q": 1, "p1": 1, "ql": 1, "d": 0}.get(shape)  # which FULL wait acquires
    for k, w in enumerate((w0, w1)):
        iv = seq[w + 1][2] == "CCTL.IVALL" and seq[w + 1][1].startswith("@P")
        if rem and acq == k and not iv: return f"FAIL C wait {k} lacks CCTL.IVALL"
        if (not rem or acq != k) and any(o[2] == "CCTL.IVALL" for o in seq[w + 1:w + 2]): return f"FAIL C wait {k} has CCTL.IVALL"
    after = {"q": w1, "p1": w1, "qr": w1, "ql": w1, "d": w0}.get(shape)
    if shape == "e":
        if not ld < w0: return "FAIL C load not before the waits"
    elif not (ld > after and (shape != "d" or ld < w1)): return "FAIL C load placement"
    return "PASS"

text = open(sys.argv[1]).read()
verbose = "-v" in sys.argv
bad = 0
for chunk in text.split("Function : ")[1:]:
    row = name(chunk.split()[0])
    if not row: continue
    seq = ops(chunk)
    # drop setup and teardown: start after the first cluster barrier wait, stop at the final one
    starts = [i for i, o in enumerate(seq) if o[2] == "CCTL.IVALL" and not o[1].startswith("@")]
    seq = seq[starts[0] + 1:starts[-1]] if len(starts) >= 2 else seq
    verdict = audit(row, seq)
    bad += not verdict.startswith("PASS")
    print(f"{row[0]:14s} {verdict}")
    if verbose: print("   ", " ".join(f"{o[0]:04x}:{o[1].split()[0] if o[1].startswith('@') else ''}{o[2]}[{o[3]}]" for o in seq))
rows = sum(1 for c in text.split("Function : ")[1:] if name(c.split()[0]))
print(f"audit: {rows} rows, {bad} failing")
sys.exit(1 if bad or rows == 0 else 0)
