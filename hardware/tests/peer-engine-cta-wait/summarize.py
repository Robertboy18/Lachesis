#!/usr/bin/env python3
"""Summarize T1476/T1477 run files: summarize.py run-test-*.txt | run-st-red-*.txt

Question and poll rows: tiles, stale and other tiles per (unit, wait, reader) over sizes, floods and builds.
Calibration rows: how many fired (any stale tile), how many at dly >= 0 (the signal sent after the issue), mixed
tiles, the smallest read-to-completion gap of a stale tile, and stale tiles read fewer than 64 cycles before the
reader saw the completion (histogram bins 0-1). Negative rows: the issuer's earlier stores read stale. Edge, per
file: question shapes (unit, wait, reader, size, flood) whose own calibration fired with the signal sent before the issue
(dly < 0) and after it (dly >= 0), and those not firing after it by flood and size. Rows of a cluster size other than 2
carry K, which joins the key."""
import re
import sys
from collections import Counter, defaultdict

KEY = ("C", "OP", "W", "R")


def rows(path):
    build = re.sub(r"^run-(test|st-red)-|\.txt$", "", path.rsplit("/", 1)[-1])
    for line in open(path):
        if "mode=" not in line or "tiles=" not in line:
            continue
        d = dict(kv.split("=", 1) for kv in line.split() if "=" in kv)
        d["build"] = build
        yield d


def main(paths):
    q = defaultdict(lambda: [0, 0, 0, 0, set()])      # tiles, stale, other, rows, builds
    poll = defaultdict(lambda: [0, 0, 0, 0])
    cal = defaultdict(lambda: [0, 0, 0, 0, 0, 1 << 62, 0, 0])  # rows, fired, rows dly>=0, fired dly>=0, mixed, min gap, stale<64, stale tiles
    neg = defaultdict(lambda: [0, 0, 0, 0])            # rows, negS, negG, negN
    first = {}
    edges = []
    for p in paths:
        shapes, before, after = set(), defaultdict(int), defaultdict(int)
        for d in rows(p):
            k = tuple(d[x] for x in KEY if x in d) + (("K" + d["K"],) if "K" in d else ())
            size = d.get("S", d.get("N"))
            m = d["mode"]
            t, s, o = int(d["tiles"]), int(d["stale_tiles"]), int(d["other_tiles"])
            if m in ("q", "cal"):
                sk = k + (int(size), int(d["flood"]))
                if m == "q":
                    shapes.add(sk)
                elif int(d["dly"]) < 0:
                    before[sk] += int(d["stale_tiles"]) > 0
                else:
                    after[sk] += int(d["stale_tiles"]) > 0
            if m == "q":
                e = q[k]; e[0] += t; e[1] += s; e[2] += o; e[3] += 1; e[4].add(d["build"])
            elif m == "poll":
                e = poll[k]; e[0] += t; e[1] += s; e[2] += o; e[3] += 1
            elif m == "cal":
                e = cal[k + (d["flood"],)]
                dly = int(d["dly"])
                e[0] += 1; e[1] += s > 0
                if dly >= 0:
                    e[2] += 1; e[3] += s > 0
                e[4] += int(d["mixed_tiles"])
                g = int(d["min_stale_gap"])
                if g >= 0:
                    e[5] = min(e[5], g)
                hs = [int(x) for x in d["hist_stale"].split(",")]
                e[6] += hs[0] + hs[1]
                e[7] += s
                if s > 0 and dly >= 0:
                    fk = k + (d["flood"], size)
                    first[fk] = max(first.get(fk, -1 << 30), dly)
            elif m == "neg":
                e = neg[(d["flood"], size)]
                e[0] += 1; e[1] += int(d["negS"]); e[2] += int(d["negG"]); e[3] += int(d["negN"])
        na = [x for x in shapes if not after[x]]
        edges.append(f"{p.rsplit('/', 1)[-1]} shapes {len(shapes)} cal fired before issue {sum(1 for x in shapes if before[x])} "
                     f"after issue {len(shapes) - len(na)} not after, by flood {dict(sorted(Counter(x[-1] for x in na).items()))} "
                     f"by size {dict(sorted(Counter(x[-2] for x in na).items()))}")
    print("# question rows: unit wait reader | rows builds | tiles | stale tiles | other tiles")
    for k in sorted(q):
        e = q[k]
        print(" ".join(k), "|", e[3], len(e[4]), "|", e[0], "|", e[1], "|", e[2])
    print("# poll rows: unit wait reader | rows | tiles | stale | other")
    for k in sorted(poll):
        e = poll[k]
        print(" ".join(k), "|", e[3], "|", e[0], "|", e[1], "|", e[2])
    print("# calibration: unit wait reader flood | rows fired | rows fired at dly>=0 | stale tiles | mixed | min stale gap | stale gap<64")
    for k in sorted(cal):
        e = cal[k]
        g = e[5] if e[5] != 1 << 62 else -1
        print(" ".join(k), "|", f"{e[1]}/{e[0]}", "|", f"{e[3]}/{e[2]}", "|", e[7], "|", e[4], "|", g, "|", e[6])
    print("# calibration: largest dly >= 0 with a stale tile: unit wait reader flood size dly")
    for k in sorted(first):
        print(" ".join(k), first[k])
    print("# negative: flood size | rows | shared stale / reads | global stale / reads")
    for k in sorted(neg, key=lambda x: (x[0], int(x[1]))):
        e = neg[k]
        print(" ".join(k), "|", e[0], "|", f"{e[1]}/{e[3]}", "|", f"{e[2]}/{e[3]}")
    print("# edge per file: question shapes whose own calibration fired before and after the issue")
    for e in edges:
        print("edge", e)


if __name__ == "__main__":
    main(sys.argv[1:])
