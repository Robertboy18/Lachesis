"""fa4-error summarize: reads check.cpp's result.txt files and prints Markdown tables (reads results only).

usage: python3 -I summarize.py <out dir> [<configs>]   (default: every */result.txt under <out dir>)
"""
import sys
from pathlib import Path


def read(p):
    return dict(line.split("=", 1) for line in p.read_text().splitlines() if "=" in line)


def main():
    out = Path(sys.argv[1])
    rows = [read(p) for p in sorted(out.glob("*/result.txt"))]
    keys = lambda r: (r["family"].split("/")[-1], int(r["sq"]), int(r["sk"]), int(r["nh"]), int(r["nb"]))
    rows.sort(key=keys)
    print("| family | sq | sk | nh×nb | κ range (in scope) | rows out of scope | O max err | O err/bound p50 / p99 / max | LSE max err | LSE err/bound p50 / p99 / max | unwritten O/LSE | nonfinite | violations | undecided | g diff |")
    print("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
    tot = {"o_checked": 0, "lse_checked": 0, "o_violations": 0, "lse_violations": 0, "o_undecided": 0, "lse_undecided": 0,
           "o_unwritten": 0, "lse_unwritten": 0, "o_nonfinite": 0, "lse_nonfinite": 0}
    worst = {"o": (0, None), "lse": (0, None)}
    fams = {}
    for r in rows:
        fam = r["family"].split("/")[-1]
        gdiff = sum(int(v) for k, v in r.items() if k.endswith("_diff_o") or k.endswith("_diff_lse"))
        guards = sum(int(v) for k, v in r.items() if "_guard_" in k)
        oos = int(r["o_out_of_scope"]) // 128
        print(f"| {fam} | {r['sq']} | {r['sk']} | {r['nh']}×{r['nb']} | {float(r['kappa_min_in_scope']):.3g}–{float(r['kappa_max_in_scope']):.4g} | {oos} | "
              f"{float(r['o_max_err']):.3g} | {float(r['o_ratio_p50']):.3g} / {float(r['o_ratio_p99']):.3g} / {float(r['o_ratio_max']):.3g} | "
              f"{float(r['lse_max_err']):.3g} | {float(r['lse_ratio_p50']):.3g} / {float(r['lse_ratio_p99']):.3g} / {float(r['lse_ratio_max']):.3g} | "
              f"{r['o_unwritten']}/{r['lse_unwritten']} | {int(r['o_nonfinite']) + int(r['lse_nonfinite'])} | "
              f"{int(r['o_violations']) + int(r['lse_violations'])} | {int(r['o_undecided']) + int(r['lse_undecided'])} | {gdiff}{' guards ' + str(guards) if guards else ''} |")
        for k in tot:
            tot[k] += int(r[k])
        for n in ("o", "lse"):
            if float(r[n + "_ratio_max"]) > worst[n][0]:
                worst[n] = (float(r[n + "_ratio_max"]), f"{fam} sq={r['sq']} sk={r['sk']}: {r[n + '_worst']}")
        f = fams.setdefault(fam, {"kmin": 1e300, "kmax": 0, "omax": 0, "lmax": 0, "op50": [], "lp50": []})
        f["kmin"] = min(f["kmin"], float(r["kappa_min"]))
        f["kmax"] = max(f["kmax"], float(r["kappa_max"]))
        f["omax"] = max(f["omax"], float(r["o_ratio_max"]))
        f["lmax"] = max(f["lmax"], float(r["lse_ratio_max"]))
        f["op50"].append(float(r["o_ratio_p50"]))
        f["lp50"].append(float(r["lse_ratio_p50"]))
    print()
    print("| family | configs | κ range (all rows) | O err/bound max | O p50 range | LSE err/bound max | LSE p50 range |")
    print("|---|---|---|---|---|---|---|")
    for fam, f in fams.items():
        print(f"| {fam} | {len(f['op50'])} | {f['kmin']:.3g}–{f['kmax']:.4g} | {f['omax']:.3g} | {min(f['op50']):.3g}–{max(f['op50']):.3g} | "
              f"{f['lmax']:.3g} | {min(f['lp50']):.3g}–{max(f['lp50']):.3g} |")
    print()
    print("totals: " + ", ".join(f"{k}={v}" for k, v in tot.items()))
    for n in ("o", "lse"):
        print(f"largest {n} err/bound: {worst[n][0]:.4g} at {worst[n][1]}")


if __name__ == "__main__":
    main()
