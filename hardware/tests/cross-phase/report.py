#!/usr/bin/env python3
"""Tabulate cross-phase runs: report.py <run.out>... prints, per row, stale/trials for each file (one column per file)."""
import re, sys

cols, rows = [], {}
for path in sys.argv[1:]:
    head = open(path).readline().strip()
    cols.append(path)
    for line in open(path):
        m = re.match(r"ROW (\S+)\s+clusters (\d+) trials (\d+) stale (\d+) other (\d+) aborts (\d+) same_sm (\d+)(?: same_tpc (\d+))?", line)
        if not m: continue
        name, _, trials, stale, other, ab, _, _ = m.groups()
        cell = f"{int(stale):,} / {int(trials):,}"
        if int(other) or int(ab): cell += f" (other {other}, aborts {ab})"
        rows.setdefault(name, {})[path] = cell
order = ["q", "qcal", "qa", "qacal", "qb", "qbcal", "qc", "qccal", "qf", "qr", "ql", "d", "dcal", "p1", "p1cal", "e"]
def key(n):
    w, s, d, f = re.match(r"([xl])_([a-z0-9]+)_([gs])_(f\d)", n).groups()
    return (w == "l", d, f, order.index(s))
print("| row | " + " | ".join(cols) + " |")
print("| --- | " + " | ".join("---:" for _ in cols) + " |")
for n in sorted(rows, key=key):
    print(f"| `{n}` | " + " | ".join(rows[n].get(c, "") for c in cols) + " |")
