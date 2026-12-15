#!/usr/bin/env python3
"""Union exact word sets by element within one backend, preserving first sample sites."""

import argparse
from collections import Counter, defaultdict
from contextlib import ExitStack
import csv
from itertools import zip_longest

FIELDS = (
    "format enable_input_d case row col expected samples wrong one_word words within_cta within_launch"
).split()
SHAPE = 64


def word_set(records):
    return {sample.split("@", 1)[0] for sample in records.split(",")}


def merge(paths, output, failed_controls):
    stats = defaultdict(Counter)
    seen = set()
    with ExitStack() as stack:
        readers = [
            csv.DictReader(stack.enter_context(open(path, newline="")), delimiter="\t")
            for path in paths
        ]
        if any(reader.fieldnames != FIELDS for reader in readers):
            raise ValueError("unexpected process report header")
        with open(output, "w", newline="") as file:
            writer = csv.DictWriter(file, FIELDS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            for rows in zip_longest(*readers):
                if None in rows:
                    raise ValueError("process reports have different element counts")
                key = tuple(rows[0][f] for f in FIELDS[:5])
                expected = rows[0]["expected"]
                if key in seen or any(
                    tuple(row[f] for f in FIELDS[:5]) != key or row["expected"] != expected
                    for row in rows
                ):
                    raise ValueError(f"mismatched element or inputs at {key}")
                seen.add(key)
                words = {}
                for row in rows:
                    for record in row["words"].split(","):
                        words.setdefault(record.split("@", 1)[0], record)
                wrong = sum(int(row["wrong"]) for row in rows)
                merged = rows[0].copy()
                merged.update(
                    samples=sum(int(row["samples"]) for row in rows),
                    wrong=wrong,
                    one_word=int(len(words) == 1),
                    words=",".join(words[key] for key in sorted(words)),
                )
                for field in ("within_cta", "within_launch"):
                    merged[field] = next((row[field] for row in rows if row[field] != "-"), "-")
                writer.writerow(merged)
                st = stats[key[:3]]
                st["cells"] += 1
                st["samples_per_element"] = merged["samples"]
                st["multiple"] += len(words) > 1
                open_cell = expected == "open" and key[2] == "fixed"
                if open_cell:
                    st["open_cells"] += 1
                    st["open_multiple"] += len(words) > 1
                    st["same_cta"] += merged["within_cta"] != "-"
                    st["same_launch"] += merged["within_launch"] != "-"
                else:
                    expected_set = set(expected.split(","))
                    st["invalid"] += bool(wrong) or any(word_set(row["words"]) != expected_set for row in rows)

    if len(stats) != 8 or any(st["cells"] != SHAPE**2 for st in stats.values()):
        raise ValueError("incomplete report")
    if any(st["open_cells"] == 0 for key, st in stats.items() if key[2] == "fixed"):
        raise ValueError("missing nonfinite observations")
    for (fmt, accum, case), st in stats.items():
        print(f"format={fmt} enable_input_d={accum} case={case} " + " ".join(f"{k}={v}" for k, v in st.items()))

    if failed_controls or any(st["invalid"] for st in stats.values()):
        print("result=INVALID controls failed or SM coverage insufficient")
        return 1
    if any(st["same_launch"] for st in stats.values()):
        print("result=REFUTES multiple words within a launch")
    elif any(st["open_multiple"] for st in stats.values()):
        print("result=REFUTES multiple words across launches or processes")
    else:
        print("result=SUPPORTS one word per element in this backend")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--failed-controls", action="store_true")
    parser.add_argument("output")
    parser.add_argument("processes", nargs="+")
    args = parser.parse_args()
    raise SystemExit(merge(args.processes, args.output, args.failed_controls))
