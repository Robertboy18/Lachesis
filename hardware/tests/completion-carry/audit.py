#!/usr/bin/env python3
"""SASS audit for completion-carry (T1461): audit.py <cuobjdump -sass listing> [-v].

Barriers sit at fixed offsets of the shared window: FULL +0x10800, EMPTY +0x10808, ACK +0x10810; W's remote arrives and
copies name rank R's EMPTY through a mapa'd base (+0x8), R's remote ACK arrive rank 0's (+0x10). For each probe kernel:
  W  every fill (the expect_tx arrive on FULL and the four UBLKCP after it), up to W's ACK wait, holds exactly one hop
     of the row's kind (copy: an expect_tx SYNCS.ARRIVE on EMPTY, then one UBLKCP; commit: one UTCBAR, .MULTICAST in
     remote rows; arrive and release: one SYNCS.ARRIVE...A1T0 on EMPTY), placed after a FULL wait (SYNCS.PHASECHK on
     +0x10800) in q_, c_ and r_ rows and before every FULL wait in k_ rows; between the fill's last copy and the hop no
     MEMBAR, FENCE or ERRBAR but the remote release's MEMBAR.ALL.CTA, MEMBAR.ALL.GPU, ERRBAR, CGAERRBAR before its arrive.
  R  in R's region (its EMPTY waits, its stage loads: LDS.128 locally, LD.E.128 remotely, and its ACK arrive) every
     EMPTY wait precedes every stage load, except r_early, whose loads all precede its waits; nothing but clock reads,
     ALU and branches lies between (no MEMBAR, FENCE or CCTL other than an acquire.cluster wait's own predicated
     CCTL.IVALL); remote acquiring waits carry that CCTL.IVALL, relaxed and local waits none. R's region is cut at its
     ACK arrives, so each trial-loop copy (unrolled or not) is judged on its own.
Positive control: each kernel is also judged against the opposite placement (q <-> k, r_early <-> acquire), which must
FAIL; a PASS there voids the audit (it could not see the difference it certifies).
Prints one line per row, PASS or FAIL with the reason; exit status 1 on any failure or no rows.
"""
import re, sys

ROWS = ["q_copy", "q_commit", "q_arrive", "c_release", "k_copy", "k_commit", "k_arrive", "r_relaxed", "r_early", "k_copy_d", "k_arrive_d", "k_commit_d"]
HOP = {"q_copy": "copy", "q_commit": "commit", "q_arrive": "arrive", "c_release": "release", "k_copy": "copy", "k_commit": "commit",
       "k_arrive": "arrive", "r_relaxed": "copy", "r_early": "copy", "k_copy_d": "copy", "k_arrive_d": "arrive", "k_commit_d": "commit"}
KEY = re.compile(r"SYNCS\.\S+|UBLKCP\S*|UTCBAR\S*|MEMBAR\.\S+|\bERRBAR|CGAERRBAR|FENCE\.\S+|CCTL\.\S+|LDS\.128|LD\.E\.128")

def name(fn):
    m = re.match(r"_Z5probeILb(\d)ELi(\d+)ELi(\d)EEv", fn)
    if not m: return None
    rem, row, fl = int(m.group(1)), int(m.group(2)), int(m.group(3))
    return ("x_" if rem else "l_") + ROWS[row] + f"_f{fl}", bool(rem), ROWS[row]

def ops(chunk):
    out = []
    for line in chunk.splitlines():
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(@!?U?P\w+\s+)?(.*?)\s*;", line)
        if not m: continue
        ins = m.group(3).strip()
        k = KEY.match(ins)
        if k:
            arg = re.search(r"\[([^\]]*)\]", ins)
            out.append((int(m.group(1), 16), (m.group(2) or "").strip(), k.group(0), arg.group(1) if arg else "", ins))
    return out

def off(o): return (re.search(r"(0x[0-9a-f]+)$", o[3]) or [None, None])[1]
def is_wait(o, offset): return "PHASECHK" in o[2] and off(o) == offset

def audit_w(seq, rem, hop, khead):
    empty = "0x8" if rem else "0x10808"
    fills = [i for i, o in enumerate(seq) if o[2].startswith("SYNCS.ARRIVE") and off(o) == "0x10800" and "A1T0" not in o[2]]
    if not fills: return "no fill"
    for f in fills:
        seg = seq[f + 1:]
        end = next((i for i, o in enumerate(seg) if is_wait(o, "0x10810")), None)
        if end is None: return f"fill at {seq[f][0]:04x}: no ACK wait after it"
        seg = seg[:end]
        cps = [i for i, o in enumerate(seg) if o[2].startswith("UBLKCP")]
        if len(cps) < 4: return f"fill at {seq[f][0]:04x}: {len(cps)} copies"
        tail = seg[cps[3] + 1:]
        if hop == "copy":
            h = [i for i, o in enumerate(tail) if o[2].startswith("SYNCS.ARRIVE") and off(o) == empty and "A1T0" not in o[2]]
            hc = [i for i, o in enumerate(tail) if o[2].startswith("UBLKCP")]
            if len(h) != 1 or len(hc) != 1 or hc[0] < h[0]: return f"fill at {seq[f][0]:04x}: copy hop {h} {hc}"
        elif hop == "commit":
            h = [i for i, o in enumerate(tail) if o[2].startswith("UTCBAR")]
            if len(h) != 1 or (rem != (tail[h[0]][2] == "UTCBAR.MULTICAST")): return f"fill at {seq[f][0]:04x}: commit {[tail[i][2] for i in h]}"
        else:
            h = [i for i, o in enumerate(tail) if o[2].startswith("SYNCS.ARRIVE") and "A1T0" in o[2] and off(o) == empty]
            if len(h) != 1: return f"fill at {seq[f][0]:04x}: arrive hop {h}"
        hi = h[0]
        fw = [i for i, o in enumerate(tail) if is_wait(o, "0x10800")]
        if not fw: return f"fill at {seq[f][0]:04x}: no FULL wait"
        if khead and not all(w > hi for w in fw): return f"fill at {seq[f][0]:04x}: a FULL wait precedes the hop"
        if not khead and not any(w < hi for w in fw): return f"fill at {seq[f][0]:04x}: hop before the FULL wait"
        if not khead and any(w > hi for w in fw): return f"fill at {seq[f][0]:04x}: a FULL wait after the hop"
        fences = [o[2] for o in tail[:hi] if o[2].startswith(("MEMBAR", "FENCE")) or "ERRBAR" in o[2]]
        want = ["MEMBAR.ALL.CTA", "MEMBAR.ALL.GPU", "ERRBAR", "CGAERRBAR"] if (rem and hop == "release") else []
        if fences != want: return f"fill at {seq[f][0]:04x}: fences before the hop {fences} != {want}"
    return f"PASS({len(fills)} fills)"

def audit_r(seq, rem, early, relaxed):
    load = "LD.E.128" if rem else "LDS.128"
    ack = "0x10" if rem else "0x10810"
    cuts = [i for i, o in enumerate(seq) if o[2].startswith("SYNCS.ARRIVE") and "A1T0" in o[2] and off(o) == ack]
    if not cuts: return "R: no ACK arrive"
    segs, start, n = [], 0, 0
    for c in cuts + [len(seq)]:
        segs.append((start, c)); start = c + 1
    for a, b in segs:
        waits = [i for i in range(a, b) if is_wait(seq[i], "0x10808")]
        loads = [i for i in range(a, b) if seq[i][2] == load]
        if not waits and not loads: continue
        if not waits or not loads: return f"R: segment at {seq[a][0]:04x}: {len(waits)} EMPTY waits, {len(loads)} stage loads"
        n += 1
        if early:
            if not max(loads) < min(waits): return f"R: segment at {seq[a][0]:04x}: a stage load after an EMPTY wait"
        else:
            if not max(waits) < min(loads): return f"R: segment at {seq[a][0]:04x}: a stage load before an EMPTY wait"
            between = [o for o in seq[max(waits) + 1:min(loads)] if not (o[2] == "CCTL.IVALL" and o[1])]
            if between: return f"R: {[o[2] for o in between]} between the wait and the loads"
        for w in waits:
            iv = w + 1 < len(seq) and seq[w + 1][2] == "CCTL.IVALL" and seq[w + 1][1].startswith("@P")
            if rem and not relaxed and not early and not iv: return "R: acquire.cluster wait without CCTL.IVALL"
            if (not rem or relaxed or early) and iv: return "R: relaxed or .cta wait with CCTL.IVALL"
    if not n: return "R: no reader segment"
    return f"PASS({n} segments)"

def judge(row, seq, swap=False):
    nm, rem, r = row
    khead = r.startswith("k_")
    early = r == "r_early"
    if swap: khead, early = not khead, not early
    w = audit_w(seq, rem, HOP[r], khead)
    if not w.startswith("PASS"): return "FAIL W " + w
    v = audit_r(seq, rem, early, r == "r_relaxed" or (swap and r == "r_early"))
    if not v.startswith("PASS"): return "FAIL " + v
    return "PASS W " + w[5:-1] + "; R " + v[5:-1]

text = open(sys.argv[1]).read()
verbose = "-v" in sys.argv
bad = rows = 0
for chunk in text.split("Function : ")[1:]:
    row = name(chunk.split()[0])
    if not row: continue
    rows += 1
    seq = ops(chunk)
    verdict = judge(row, seq)
    ctl = judge(row, seq, swap=True)
    ok = verdict.startswith("PASS") and ctl.startswith("FAIL")
    bad += not ok
    print(f"{row[0]:16s} {verdict}" + ("" if ctl.startswith("FAIL") else "   CONTROL PASSED (audit blind): " + ctl))
    if verbose: print("   ", " ".join(f"{o[0]:04x}:{o[1]}{o[2]}[{o[3]}]" for o in seq))
print(f"audit: {rows} rows, {bad} failing")
sys.exit(1 if bad or rows == 0 else 0)
