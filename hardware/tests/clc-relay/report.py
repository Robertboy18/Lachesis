#!/usr/bin/env python3
"""T1541: per build, each row's trials and stale reads, and for each question row the stale reads the delay rows
predict at its lags (x_flag and x_bar from the x_delay rows). The delay rows are pooled by 64-cycle lag bin. A response
once landed stays, so an unrelayed read's stale rate can only fall with lag; small late bins hold trials that ran late
and read high rates, so each bin's rate is taken as the least rate of any bin (of at least 100 trials) at or below it,
and a question bin is given that running minimum at the nearest such bin at or above it; question trials past the last
such bin are predicted 0. This still treats landing as independent of lag (see the record).
Usage: report.py run.txt [run.txt ...]"""
import re, sys
from collections import defaultdict

for path in sys.argv[1:]:
    rows, bins = {}, defaultdict(lambda: defaultdict(lambda: [0, 0]))
    for line in open(path):
        m = re.match(r"row (\S+)\s+delay\s+(\d+) trials (\d+) stale (\d+) marker_read (\d+) nomark (\d+) canceled (\d+) meanlag (\d+)", line)
        if m:
            key = m.group(1) if not m.group(1).endswith("_delay") else f"{m.group(1)}{m.group(2)}"
            rows[key] = tuple(int(x) for x in m.groups()[2:])
            continue
        m = re.match(r"bin (\S+)\s+delay\s+(\d+) cycles (\d+)\.\.\d+ n (\d+) stale (\d+)", line)
        if m:
            name = m.group(1)
            b = int(m.group(3)) // 64
            bins[name][b][0] += int(m.group(4))
            bins[name][b][1] += int(m.group(5))
    print(f"== {path}")
    for k, (t, s, mk, nm, cn, lag) in rows.items():
        print(f"  {k:12s} trials {t:9d} stale {s:9d} ({100.0 * s / max(t, 1):6.2f}%) marker {mk:9d} nomark {nm} meanlag {lag}")
    for q in ("q_flag", "q_bar", "q_mbar", "q_self", "x_flag", "x_bar"):
        if q not in bins:
            continue
        cal = bins.get("x_delay" if q.startswith("x_") else "c_delay", {})  # the two-CTA rows: x_delay
        cb = sorted(b for b, (n, _) in cal.items() if n >= 100 and b < 127)
        rate, lo = {}, 1.0
        for c in cb:
            lo = min(lo, cal[c][1] / cal[c][0])
            rate[c] = lo
        pred, covered, uncovered, top = 0.0, 0, 0, 0
        for b, (n, s) in bins[q].items():
            if b == 127:
                top += n
            up = [c for c in cb if c >= b]
            if up:
                pred += n * rate[up[0]]
                covered += n
            else:
                uncovered += n
        obs = sum(s for n, s in bins[q].values())
        print(f"  {q}: stale {obs}; delay rows predict at least {pred:.0f} over {covered} trials "
              f"({uncovered} past the last delay bin, {cb[-1] * 64 if cb else 0} cycles; {top} at or past 8,128 cycles)")
