#!/usr/bin/env python3
"""Descriptive tables beside analyze.py's counts (written after the freeze; it changes no counting rule).

usage: describe.py INDEX.json VERDICTS.tsv GUARD.tsv OVERLAP.txt RESULTS.tsv [RESULTS.tsv ...]

- The distribution that survives calibration (the critic's point: "0 of n" bounds programs drawn from DIST and then
  conditioned on calibration): calibrated programs by placement, cycle (communication edges) and ordering edges.
- The rate without the programs that overlap litmus/ (equal up to renaming or of the same shape, overlap.txt).
- How often the machine showed admitted outcomes at all, by placement and weakening: the harness's sensitivity.
"""
import collections, json, os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import analyze  # noqa: E402

K = analyze.K


def main():
    idx = json.load(open(sys.argv[1]))
    ver = {}
    for line in open(sys.argv[2]):
        p = line.rstrip("\n").split("\t")
        ver[p[0]] = p[5] if len(p) > 5 else ""
    guard = {}
    for line in open(sys.argv[3]):
        p = line.rstrip("\n").split("\t")
        guard[p[0]] = len(p) > 5 and "outcome admitted" in p[5]
    over = {l.split("\t")[1].replace(".litmus", "") for l in open(sys.argv[4]) if l.strip() and not l.startswith("#")}
    seen, ok = collections.Counter(), set()
    for path in sys.argv[5:]:
        for line in open(path):
            p = line.rstrip("\n").split("\t")
            if len(p) > 3 and p[1] == "OK":
                seen[p[0]] += int(p[3]); ok.add(p[0])

    def forb(n):
        pr, out = analyze.parts(ver.get(n, ""))
        return pr in ("clean", "race") and out == "forbidden" and guard.get(n, False)

    def cal(t):
        pr, out = analyze.parts(ver.get(t, ""))
        return pr in ("clean", "race") and out == "admitted" and t in ok and seen[t] >= K

    tab = collections.defaultdict(collections.Counter)
    rate = collections.Counter()
    for e in idx:
        a = e["name"]
        if not e["twins"] or not forb(a) or a not in ok:
            continue
        c = [cal(t["name"]) for t in e["twins"]]
        if not any(c):
            continue
        strict = all(c)
        kinds = "+".join(sorted({k for _, k in e["edges"]}))
        for key, val in (("placement", e["placement"]), ("cycle", "+".join(e["com"])), ("ordering edges", kinds),
                         ("weakenings calibrated", "+".join(sorted({t["weakening"]["what"] for t, x in zip(e["twins"], c) if x})))):
            tab[key][val] += 1
        pr = analyze.parts(ver[a])[0]
        for subset in ("all", "without overlap") if a not in over else ("all",):
            rate[(subset, pr, "strict" if strict else "loose", seen[a] > 0)] += 1
    print("## Calibrated programs (at least one edge), by")
    for key in tab:
        print(f"{key}:\t" + "; ".join(f"{v} {k}" for k, v in tab[key].most_common()))
    print("\n## Rate with and without the programs overlapping litmus/ (loose counts include the strict ones)")
    for subset in ("all", "without overlap"):
        for pr in ("clean", "race"):
            s = [rate[(subset, pr, "strict", b)] for b in (True, False)]
            lo = [s[i] + rate[(subset, pr, "loose", b)] for i, b in enumerate((True, False))]
            if sum(lo):
                print(f"{subset}\t{pr}\tstrict: seen {s[0]} of {sum(s)}\tcalibrated: seen {lo[0]} of {sum(lo)}"
                      f"\tupper95 {analyze.upper95(lo[0], sum(lo)):.4f}")
    print("\n## Admitted files run: outcome seen at least once / at least K times, by placement and by weakening")
    sens = collections.defaultdict(lambda: [0, 0, 0])
    for e in idx:
        for n, w in [(e["name"], "original")] + [(t["name"], t["weakening"]["what"]) for t in e["twins"]]:
            pr, out = analyze.parts(ver.get(n, ""))
            if pr in ("clean", "race") and out == "admitted" and n in ok:
                for key in (e["placement"], w):
                    s = sens[key]; s[0] += 1; s[1] += seen[n] > 0; s[2] += seen[n] >= K
    for key, (n_, a1, ak) in sorted(sens.items()):
        print(f"{key}\t{n_} run\tseen {a1}\tseen >= {K}: {ak}")


if __name__ == "__main__":
    main()
