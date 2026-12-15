#!/usr/bin/env python3
"""Tabulate completion-carry runs: report.py <run.out>... prints one table per file: per row, the trials with a stale
word over all trials (and stale words), then fired/trials in the gap strata (R's stamp less W's at its FULL return):
below 0 (R read before W saw FULL) and at or above 0 (after it; with no chain from W's observation in k_ rows)."""
import re, sys

PAT = re.compile(r"ROW (\S+)\s+ctas (\d+) trials (\d+) words (\d+) stale (\d+) other (\d+) fired (\d+) long (\d+)(.*)")
BIN = re.compile(r"gap_unit (\S+) gap_mean (-?\d+) gap_min (-?\d+) gap_max (-?\d+) fired/trials_by_gap <-1024 (\d+)/(\d+) \[-1024,0\) (\d+)/(\d+) \[0,1024\) (\d+)/(\d+) >=1024 (\d+)/(\d+)")

def pct(a, b): return f"{100.0 * a / b:.2f}%" if b else "-"

for path in sys.argv[1:]:
    print(f"\n{path}\n")
    print("| row | fired / trials | stale words | gap unit, mean [min, max] | fired / trials, gap < 0 | fired / trials, gap >= 0 | other, long |")
    print("| --- | ---: | ---: | --- | ---: | ---: | --- |")
    for line in open(path):
        m = PAT.match(line)
        if not m: continue
        name, ctas, trials, words, stale, other, fired, lng, rest = m.groups()
        trials, fired = int(trials), int(fired)
        b = BIN.search(rest)
        if b:
            unit, mean, lo, hi = b.group(1), b.group(2), b.group(3), b.group(4)
            v = list(map(int, b.groups()[4:]))
            neg_f, neg_t = v[0] + v[2], v[1] + v[3]
            pos_f, pos_t = v[4] + v[6], v[5] + v[7]
            gap = f"{unit}, {mean} [{lo}, {hi}]"
            negs, poss = f"{neg_f:,} / {neg_t:,}", f"{pos_f:,} / {pos_t:,}"
        else:
            gap = negs = poss = ""
        print(f"| `{name}` | {fired:,} / {trials:,} ({pct(fired, trials)}) | {int(stale):,} | {gap} | {negs} | {poss} | {other}, {lng} |")
