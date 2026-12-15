#!/usr/bin/env python3
"""Summarize commit-release runs: report.py <OUT dir>. For each build (OUT/<ptxas>-p<pads>-f<flood>/run.out) prints every
row's trials, stale cells, stale trials, gaps (C's read stamp less A's target stamp, cycles; gapB from B's commit stamp),
inversions and store counts; then k_direct_d's completion edge (the last 32-cycle bin with a stale trial and the first bin
from which every populated bin is fresh) and, for each question row, `expected`: the stale trials k_direct_d's per-bin
stale rate predicts at that row's own read times (sum over bins of the row's trials times k_direct_d's stale fraction;
q_first_order and q_first_order2 use k_first_order's and k_first_order2's own profiles).
`early` counts the question row's trials read before that profile's edge (bins below its last stale bin + 32): the trials
whose reads came, by A's stamp, while the calibration's target was often still incomplete. A stamp taken late (A stalled
between the target's issue and its clock read, as in a time slice) also lands a trial there, so a handful of early trials
is not evidence beyond delay. A question row's zero is beyond delay only where `expected` is well above 1 over many early
trials; otherwise the read came after the completion edge and the zero shows only when the signal was observed."""
import os, re, sys


def parse(path):
    rows = {}
    cur = None
    for line in open(path):
        if line.startswith("ROW "):
            f = line.split()
            name = f[1]
            kv = {}
            for i in range(2, len(f) - 1):
                if re.fullmatch(r"-?\d+", f[i + 1]) and not re.fullmatch(r"-?\d+", f[i]):
                    kv[f[i]] = int(f[i + 1])
            rows[name] = {"kv": kv, "bins": {}}
            cur = name
        elif line.startswith("  bins") and cur:
            for lo, t, s in re.findall(r" (-?\d+):(\d+)/(\d+)", line):
                rows[cur]["bins"][int(lo)] = (int(t), int(s))
    return rows


def main():
    out = sys.argv[1]
    for d in sorted(os.listdir(out)):
        p = os.path.join(out, d, "run.out")
        if not os.path.exists(p):
            continue
        rows = parse(p)
        audit = open(os.path.join(out, d, "audit.txt")).read().strip().splitlines()[-1] if os.path.exists(os.path.join(out, d, "audit.txt")) else "audit ?"
        print(f"== {d} ({audit})")
        kd = rows.get("k_direct_d", {}).get("bins", {})
        prof = {k: {b: (s / t if t else 0.0) for b, (t, s) in rows.get(k, {}).get("bins", {}).items()} for k in ("k_direct_d", "k_first_order", "k_first_order2")}
        cal = {"q_first_order": "k_first_order", "q_first_order2": "k_first_order2"}
        stale_bins = [b for b, (t, s) in kd.items() if s]
        edge_last = max(stale_bins) if stale_bins else None
        fresh_from = min((b for b in kd if b > (edge_last if edge_last is not None else -2)), default=None)
        print(f"   k_direct_d: last bin with a stale trial {edge_last}, fresh from bin {fresh_from} (32-cycle bins of C's read stamp less A's target stamp)")
        edges = {k: max((b for b, (t, s) in rows.get(k, {}).get("bins", {}).items() if s), default=None) for k in prof}
        print(f"   {'row':16} {'trials':>9} {'stale_cells':>12} {'stale_tr':>9} {'gap_min':>7} {'gap_mean':>8} {'gap_max':>7} {'gapB_mean':>9} {'inv':>6} {'store_stale/words':>20} {'expected':>9} {'early':>6}")
        for name, r in rows.items():
            kv = r["kv"]
            exp, early = "", ""
            if name.startswith("q_") and r["bins"]:
                rate = prof[cal.get(name, "k_direct_d")]
                e = sum(t * rate.get(b, 0.0) for b, (t, s) in r["bins"].items())
                exp = f"{e:.1f}"
                edge = edges[cal.get(name, "k_direct_d")]
                early = sum(t for b, (t, s) in r["bins"].items() if edge is not None and b <= edge)
            st = f"{kv.get('store_stale', '')}/{kv.get('store_words', '')}" if "store_words" in kv else ""
            print(f"   {name:16} {kv.get('trials', 0):>9} {kv.get('stale', 0):>12} {kv.get('stale_trials', 0):>9} {kv.get('gap_min', ''):>7} {kv.get('gap_mean', ''):>8} {kv.get('gap_max', ''):>7} {kv.get('gapB_mean', ''):>9} {kv.get('inversions', ''):>6} {st:>20} {exp:>9} {early:>6}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
