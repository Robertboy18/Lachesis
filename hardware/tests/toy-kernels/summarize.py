#!/usr/bin/env python3
"""Sum toyrun's row outputs. Usage: summarize.py DIR...: every DIR/<version>/<row>.txt (runs.py's layout) or DIR/<row>.txt.
Prints one line per row (version, row, launches, checked words, failures, the outcome counts or HANG/FAULT) and, per
program (the row name up to its first `-b`, `-g` or `-n` field), the totals."""
import collections, os, re, sys

tot = collections.defaultdict(lambda: [0, 0, 0, 0, set(), [], 0, 0])  # launches, checked, failures, rows, versions, events, extra checked, extra failures
for d in sys.argv[1:]:
    files = []
    for root, _, fs in os.walk(d):
        files += [os.path.join(root, f) for f in fs if f.endswith(".txt") and f != "summary.txt"]
    for f in sorted(files):
        rel = os.path.relpath(f, d)
        version = os.path.dirname(rel) or "-"
        row = os.path.basename(f)[:-4]
        txt = open(f).read()
        m = re.search(r"RESULT launches (\d+) checked (\d+) failures (\d+)", txt)
        ev = [l for l in txt.splitlines() if l.startswith(("HANG", "FAULT"))]
        outc = [l[8:] for l in txt.splitlines() if l.startswith("OUTCOME")]
        prog = re.split(r"-(?:b|g|n)\d", row)[0]
        t = tot[prog]
        if m:
            a, c, fl = map(int, m.groups())
            t[0] += a; t[1] += c; t[2] += fl
        t[3] += 1; t[4].add(version); t[5] += ev
        x = re.search(r"partial_ctr_checked (\d+) partial_ctr_failures (\d+)", txt)
        if x:
            t[6] += int(x.group(1)); t[7] += int(x.group(2))
        print(f"{version}\t{row}\t" + (f"{m.group(1)}\t{m.group(2)}\t{m.group(3)}" if m else "-\t-\t-") +
              ("\t" + "; ".join(ev + outc) if ev or outc else ""))
print()
for prog, (a, c, fl, n, vs, ev, xc, xf) in sorted(tot.items()):
    print(f"TOTAL {prog}: rows {n}, versions {','.join(sorted(vs))}, launches {a:,}, checked {c:,}, failures {fl:,}"
          + (f", partials and counter checked {xc:,}, failures {xf:,}" if xc else "")
          + (f", {len(ev)} rows ended {sorted(set(e.split()[0] for e in ev))}" if ev else ""))
