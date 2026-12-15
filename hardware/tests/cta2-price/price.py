"""The cta2-price summary of one bench's timing.csv (one toolchain, one shape). Usage:
    python3 -I -B price.py timing.csv checks.txt bench.out gpu.csv > summary.md

Per arm, each round's ratio (the arm's microseconds per launch over its own adjacent B batch's): mean with its 95% t
interval, sd, median with its order-statistic 95% interval, 10th-90th percentiles, lag-1 autocorrelation (hwprice4's
statistics, EPRICE1's median interval); over R (each round's ratio over that round's A/A ratio, the price net of a
module switch); over E for the relay placements, EP and the added warp's arms (EW, G4, G6), over RA for H9 (the
E-mapa and E-b128 price beside the `.acquire.cluster` response waits they follow); G5, which replaces E's wait too,
over R. A second table compares routes round by round: G4 over EW (the relays' fences alone), G4 and G5 over G1 (the
relay warp against the producer's relay), G6 over G4 (one fence for two relays against one each). The noise floor is R's: its mean interval and its sd per round. The
calibration CAL (B plus a tail spin of 1% of B's launch time) shows the timer resolves 1% when its interval excludes
1 and lies within [1.005, 1.015]. An arm is "free within 1%" when the upper end of its own price's interval (over E for
G1, G2, G3, EP, EW, G4 and G6, over RA for H9, over R for the rest) is at most 1.01, and "above 1%" when its lower
end exceeds 1.01. 2 x 3 benches x 15 or 16 arms give about 95 intervals at 95%: a few may miss by chance. A bench whose checks failed, or whose GPU samples carry a clock-event reason other than
0 (idle) or 0x1 (GPU idle), is marked inc.
"""
import csv, math, os, re, statistics, sys

OVER = {"G1": "E", "G2": "E", "G3": "E", "EP": "E", "EW": "E", "G4": "E", "G6": "E", "H9": "RA"}
ROUTES = [("G4", "EW"), ("G4", "G1"), ("G5", "G1"), ("G6", "G4")]  # (arm, against): routes compared round by round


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
    deciles = statistics.quantiles(ratios, n=10, method="inclusive")
    centred = [r - mean for r in ratios]
    lag1 = sum(x * y for x, y in zip(centred, centred[1:])) / sum(x * x for x in centred) if sd > 0 else 0.0
    return {"n": n, "mean": mean, "sd": sd, "ci": (mean - half, mean + half), "median": statistics.median(ratios),
            "median_ci": median_interval(ratios), "p10_p90": (deciles[0], deciles[-1]), "lag1": lag1}


def iv(d):
    return f"{d['mean']:.4f} [{d['ci'][0]:.4f}, {d['ci'][1]:.4f}]"


def main(timing, checks, bench, gpu):
    rows = list(csv.DictReader(open(timing, newline="")))
    if not rows or [int(r["round"]) for r in rows] != list(range(len(rows))):
        raise SystemExit(f"{timing}: incomplete timing rounds")
    arms = [c[:-3] for c in rows[0] if c.endswith("_us") and not c.endswith("_base_us")]
    ratio, med, base = {}, {}, {}
    for arm in arms:
        b = [float(r[f"{arm}_base_us"]) for r in rows]
        o = [float(r[f"{arm}_us"]) for r in rows]
        if not all(math.isfinite(v) and v > 0 for v in b + o):
            raise SystemExit(f"{timing}: invalid event times")
        ratio[arm] = [x / y for x, y in zip(o, b)]
        med[arm], base[arm] = statistics.median(o), statistics.median(b)
    check_lines = [l.strip() for l in open(checks) if ": clusters_ran=" in l]
    checks_ok = bool(check_lines) and all(l.endswith("ok=1") for l in check_lines)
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
    full0 = {}
    for l in check_lines:
        m = re.match(r"(\S+) before timing: .* (full0_rank0=\S+ full0_rank1=\S+)", l)
        if m:
            full0[m.group(1)] = m.group(2)
    if "H9" in full0:
        same = full0["H9"] == full0["B"]
        print(f"- E-mapa: rank 0's FULL[0] as each rank's producer formed it, B (mapa.u64): `{full0['B']}`, H9 "
              f"(mapa.shared::cluster.u32): `{full0['H9']}`: {'the same' if same else 'DIFFERENT'}")
    print(f"- checks: {'all ok' if checks_ok else 'FAILED (see checks.txt)'}; clock-event reasons seen: "
          f"{sorted(hex(r) for r in reasons) or 'no samples'}{'' if clean else ' (inc.)'}")
    aa = describe(ratio["R"])
    cal = describe(ratio["CAL"])
    print(f"- noise floor (A/A, R over B): {iv(aa)}, sd per round {aa['sd']:.4f}")
    sees = 1.005 <= cal["ci"][0] and cal["ci"][1] <= 1.015
    print(f"- calibration (CAL, +1% tail spin): {iv(cal)}; the timer {'sees' if sees else 'does NOT resolve'} 1%")
    print()
    print("| arm | B median us | arm median us | over B | over R | over E / RA | median over B [95%] | sd | lag-1 | reading |")
    print("|---|---|---|---|---|---|---|---|---|---|")
    for arm in arms:
        d = describe(ratio[arm])
        r = describe([v / a for v, a in zip(ratio[arm], ratio["R"])]) if arm != "R" else None
        ref = OVER.get(arm)
        e = describe([v / w for v, w in zip(ratio[arm], ratio[ref])]) if ref in ratio else None
        x = e or r  # the edit's own price: over E (the relay placements, EP) or RA (H9), else over R
        if arm in ("R", "CAL"):
            reading = "control"
        elif x["ci"][1] <= 1.01:
            reading = "free within 1%"
        elif x["ci"][0] > 1.01:
            reading = "above 1%"
        else:
            reading = "straddles 1%"
        reading += f" (over {ref})" if e else ""
        if not checks_ok or not clean:
            reading += " (inc.)"
        print(f"| {arm} | {base[arm]:.2f} | {med[arm]:.2f} | {iv(d)} | {iv(r) if r else '-'} | "
              f"{(ref + ' ' + iv(e)) if e else '-'} | {d['median']:.4f} [{d['median_ci'][0]:.4f}, "
              f"{d['median_ci'][1]:.4f}] | {d['sd']:.4f} | {d['lag1']:.2f} | {reading} |")
    pairs = [(a, b) for a, b in ROUTES if a in ratio and b in ratio]
    if pairs:
        print()
        print("| route | over | mean [95%] | median [95%] | sd |")
        print("|---|---|---|---|---|")
        for a, b in pairs:
            d = describe([v / w for v, w in zip(ratio[a], ratio[b])])
            print(f"| {a} | {b} | {iv(d)} | {d['median']:.4f} [{d['median_ci'][0]:.4f}, {d['median_ci'][1]:.4f}] | "
                  f"{d['sd']:.4f} |")


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit(__doc__)
    main(*sys.argv[1:])
