"""samebin.py DIR: T1487's same-bin prediction. For each build (DIR/run-<tool>.txt), each cluster size K, reader R and rank group:
the question's differing reads and trials; the calibration's per-64-cycle-bin rate (all delays pooled); the prediction
sum over bins of q_trials[b] * rate[b] (bins with no calibration trial count 0); the reference row likewise; Q's bin range."""
import re, sys, os
d = sys.argv[1]; tools = ["13.3", "12.9", "13.0", "13.1", "13.2", "jit"]
print("build row ranks q_differing q_trials predicted q_bins ref_differing ref_trials ref_predicted cal_rate_at_q_bins")
for t in tools:
    p = os.path.join(d, f"run-{t}.txt")
    if not os.path.exists(p): continue
    bins = {}; rows = {}
    for l in open(p):
        w = l.split()
        if l.startswith("bin "):
            name, grp, lo, n, dif = w[1], w[5], int(w[7].split("..")[0]), int(w[9]), int(w[11])
            b = bins.setdefault((name, grp), {}); x = b.setdefault(lo, [0, 0]); x[0] += n; x[1] += dif
        elif l.startswith("row "):
            name, grp = w[1], w[5]; kv = dict(zip(w[6::2], w[7::2]))
            r = rows.setdefault((name, grp), [0, 0, 0]); r[0] += int(kv["trials"]); r[1] += int(kv["differing"]); r[2] += int(kv["nomark"])
    for (name, grp), (n, dif, nom) in rows.items():
        if not name.startswith("q_"): continue
        tag = name[2:]; cal = bins.get(("cal_" + tag, grp), {}); qb = bins.get((name, grp), {}); rb = bins.get(("ref_" + tag, grp), {})
        rate = {lo: x[1] / x[0] for lo, x in cal.items() if x[0]}
        pred = sum(x[0] * rate.get(lo, 0) for lo, x in qb.items()); rpred = sum(x[0] * rate.get(lo, 0) for lo, x in rb.items())
        rr = rows.get(("ref_" + tag, grp), [0, 0, 0]); lo_, hi_ = min(qb), max(qb) + 63
        crate = sum(cal[lo][1] for lo in qb if lo in cal) / max(1, sum(cal[lo][0] for lo in qb if lo in cal))
        print(t, tag, grp, dif, n, f"{pred:.0f}", f"{lo_}..{hi_}", rr[1], rr[0], f"{rpred:.0f}", f"{crate:.3f}", "nomark" if nom or rr[2] else "")
