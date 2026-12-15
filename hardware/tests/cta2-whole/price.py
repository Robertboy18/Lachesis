"""The cta2-whole summary of one bench's timing.csv (one toolchain, one shape). Usage:
    python3 -I -B price.py timing.csv checks.txt bench.out gpu.csv > summary.md

Per arm, each round's ratio (the arm's microseconds per launch over its own adjacent B batch's): mean with its 95% t
interval, sd, median with its order-statistic 95% interval, lag-1 autocorrelation (T1448's statistics, from hwprice4
and EPRICE1). Over R: each round's ratio over that round's A/A ratio. The noise floor is R's interval and sd. The
calibration CAL (B plus a start spin of 1% of B's launch time) shows the timer resolves 1% when its interval excludes
1 and lies within [1.005, 1.015]. The table's reading is of each arm's own price: G1 over E (the relay with its
`.acquire.cluster` waits beyond E-reacquire, HW-G1's question), A over E (those waits alone), G4 over W (the relay
warp's protocol, with E's waits, the `.acquire.cluster` waits and its response hand-back, beyond its register plan),
HWCTA6's relays on the producer over E (G7, G8, G9: each beyond E-reacquire, as G1) and F over A (G1's fences alone,
beyond the `.acquire.cluster` waits), and the rest over R. "Free within 1%" when that interval's upper end is at most
1.01, "above 1%" when its lower end exceeds 1.01. A second table gives compound prices round by round: G1 over A (the
relay's fence, arrive and counts alone), G1, G4 and W over B, G4 over G1; G7 over G1 (the fence-then-relaxed-arrive
form), G7 over F (the arrives and counts beyond the fences), G8 over G7 (one fence for two relays), G9 over G8 (that
fence off the refill path). A bench whose checks failed,
or whose GPU samples carry a clock-event reason other than 0 or 0x1 (idle), is marked inc.
"""
import csv, math, os, re, statistics, sys

OVER = {"G1": "E", "A": "E", "G4": "W", "G7": "E", "F": "A", "G8": "E", "G9": "E"}
ROUTES = [("G1", "A"), ("G1", "B"), ("G4", "B"), ("W", "B"), ("G4", "G1"),
          ("G7", "G1"), ("G7", "F"), ("G8", "G7"), ("G9", "G8")]


def t975(df):
    return 1.959964 + 2.37 / df + 2.8 / df ** 2  # Student's t 0.975 quantile, within 1e-3 for df >= 10 (hwprice4)


def median_interval(values):
    """The order-statistic 95% interval for the median (EPRICE1's)."""
    ordered, count, tail, rank = sorted(values), len(values), 0, 0
    for index in range(count // 2):
        tail += math.comb(count, index)
        if tail * 40 > 2 ** count:
            break
        rank = index
    return [ordered[rank], ordered[-1 - rank]]


def describe(ratios):
    n = len(ratios)
    mean, sd = statistics.fmean(ratios), statistics.stdev(ratios)
    half = t975(n - 1) * sd / math.sqrt(n)
    centred = [r - mean for r in ratios]
    lag1 = sum(x * y for x, y in zip(centred, centred[1:])) / sum(x * x for x in centred) if sd > 0 else 0.0
    return {"n": n, "mean": mean, "sd": sd, "ci": (mean - half, mean + half), "median": statistics.median(ratios),
            "median_ci": median_interval(ratios), "lag1": lag1}


def iv(d):
    return f"{d['mean']:.4f} [{d['ci'][0]:.4f}, {d['ci'][1]:.4f}]"


def reading(d):
    return "free within 1%" if d["ci"][1] <= 1.01 else "above 1%" if d["ci"][0] > 1.01 else "straddles 1%"


def main(timing, checks, bench, gpu):
    rows = list(csv.DictReader(open(timing, newline="")))
    if not rows or [int(r["round"]) for r in rows] != list(range(len(rows))):
        raise SystemExit(f"{timing}: incomplete timing rounds")
    arms = [c[:-3] for c in rows[0] if c.endswith("_us") and not c.endswith("_base_us")]
    ratio, med, base = {"B": [1.0] * len(rows)}, {}, {}
    for arm in arms:
        b = [float(r[f"{arm}_base_us"]) for r in rows]
        o = [float(r[f"{arm}_us"]) for r in rows]
        if not all(math.isfinite(v) and v > 0 for v in b + o):
            raise SystemExit(f"{timing}: invalid event times")
        ratio[arm] = [x / y for x, y in zip(o, b)]
        med[arm], base[arm] = statistics.median(o), statistics.median(b)
    check_lines = [l.strip() for l in open(checks) if " ok=" in l]
    checks_ok = bool(check_lines) and all(l.endswith("ok=1") for l in check_lines)
    matches = sorted({m.group(0) for l in check_lines for m in [re.search(r"match=\S+", l)] if m})
    reasons = set()
    try:
        for line in open(gpu):
            m = re.search(r"(0x[0-9a-fA-F]+)\s*$", line.strip())
            if m:
                reasons.add(int(m.group(1), 16))
    except OSError:
        pass
    clean = reasons <= {0, 1}
    where = os.path.dirname(os.path.abspath(timing))
    print(f"# {os.path.basename(os.path.dirname(where))} {os.path.basename(where)}: {len(rows)} rounds")
    print()
    for line in open(bench):
        if line.startswith(("device=", "shape=", "calibration", "arm=")):
            print(f"- `{line.strip()}`")
    print(f"- checks: {'all ok' if checks_ok else 'FAILED (see checks.txt)'} ({', '.join(matches) or 'no comparisons'}); "
          f"clock-event reasons seen: {sorted(hex(r) for r in reasons) or 'no samples'}{'' if clean else ' (inc.)'}")
    aa, cal = describe(ratio["R"]), describe(ratio["CAL"])
    print(f"- noise floor (A/A, R over B): {iv(aa)}, sd per round {aa['sd']:.4f}")
    sees = 1.005 <= cal["ci"][0] and cal["ci"][1] <= 1.015
    print(f"- calibration (CAL, +1% start spin): {iv(cal)}; the timer {'sees' if sees else 'does NOT resolve'} 1%")
    print()
    print("| arm | B median us | arm median us | over B | over R | own price (over) | median over B [95%] | sd | lag-1 | reading |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for arm in arms:
        d = describe(ratio[arm])
        r = describe([v / a for v, a in zip(ratio[arm], ratio["R"])]) if arm != "R" else None
        ref = OVER.get(arm)
        e = describe([v / w for v, w in zip(ratio[arm], ratio[ref])]) if ref in ratio else None
        x = e or r
        text = "control" if arm in ("R", "CAL") else reading(x) + (f" (over {ref})" if e else " (over R)")
        if not checks_ok or not clean:
            text += " (inc.)"
        print(f"| {arm} | {base[arm]:.2f} | {med[arm]:.2f} | {iv(d)} | {iv(r) if r else '-'} | "
              f"{(iv(e) + ' (' + ref + ')') if e else '-'} | {d['median']:.4f} [{d['median_ci'][0]:.4f}, "
              f"{d['median_ci'][1]:.4f}] | {d['sd']:.4f} | {d['lag1']:.2f} | {text} |")
    pairs = [(a, b) for a, b in ROUTES if a in ratio and b in ratio]
    if pairs:
        print()
        print("| compound | over | mean [95%] | median [95%] | sd | reading |")
        print("|---|---|---|---|---|---|")
        for a, b in pairs:
            d = describe([v / w for v, w in zip(ratio[a], ratio[b])])
            print(f"| {a} | {b} | {iv(d)} | {d['median']:.4f} [{d['median_ci'][0]:.4f}, {d['median_ci'][1]:.4f}] | "
                  f"{d['sd']:.4f} | {reading(d)} |")


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
