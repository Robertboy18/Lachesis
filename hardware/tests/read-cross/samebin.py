#!/usr/bin/env python3
"""samebin.py run-*.txt (or runb-*.txt): per build, the question rows' (q, c70) expected fresh trials if their waits were mere delays:
each 64-cycle wait-length bin's question trials times the fresh rate of the calibration trials (cal, every D) in the
same bin, summed over the bins where the calibration has at least MIN = 1,000 trials (a sparse bin's rate means nothing;
T1487 used the same floor), T1157's rule: a zero counts beyond delay when this is >= 100."""
import re, sys
MIN = 1000
for path in sys.argv[1:]:
    rows = {}
    for line in open(path):
        m = re.match(r"(\w+) D=(\d+) wait_bins\(bin=64 cycles, trials/trials_fresh\):(.*)", line)
        if m: rows[(m.group(1), int(m.group(2)))] = {int(b): (int(n), int(f)) for b, n, f in re.findall(r" (\d+):(\d+)/(\d+)", m.group(3))}
    pre = "p" if any(n.startswith("p") for n, _ in rows) else ""   # test-b.cu's rows are prefixed p
    cal = {}
    for (name, d), bins in rows.items():
        if name != pre + "cal": continue
        for b, (n, f) in bins.items():
            if b == 63: continue
            N, F = cal.get(b, (0, 0)); cal[b] = (N + n, F + f)
    for q in (pre + "q", pre + "c70"):
        bins = rows.get((q, 0), {})
        pred = sum(n * cal[b][1] / cal[b][0] for b, (n, f) in bins.items() if b in cal and cal[b][0] >= MIN)
        cov = sum(n for b, (n, f) in bins.items() if b in cal and cal[b][0] >= MIN); tot = sum(n for n, f in bins.values())
        obs = sum(f for n, f in bins.values())
        print(f"{path.split('/')[-1]} {q}: trials {tot}, in calibrated bins {cov}, observed fresh {obs}, same-bin prediction {pred:.0f}")
