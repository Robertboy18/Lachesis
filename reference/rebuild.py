#!/usr/bin/env python3
"""Rebuild `ptx-isa-9.4.txt`, the plain-text PTX ISA that the Lean files, litmus tests and hardware records cite by line
(`S:<lines>`), from the two pages NVIDIA publishes in its CUDA documentation archive.

    python3 reference/rebuild.py [OUT]            download both pages and write OUT (default: ptx-isa-9.4.txt here)
    python3 reference/rebuild.py OUT PAGE94 PAGE95  use saved copies of the two pages instead

Lines 1 to 53302 are the PTX ISA 9.4 page (`PAGE94`) as `render` writes it, after one empty line. The lines after them
are the addendum, `addendum-9.5.txt` here, in which each line `@@ 9.5 FIRST COUNT` stands for COUNT lines of the
PTX ISA 9.5 page (`PAGE95`) as `render` writes it, from its line FIRST.
"""

import hashlib
import html
import re
import sys
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
PAGE94 = "https://docs.nvidia.com/cuda/archive/13.4.1/parallel-thread-execution/index.html"
PAGE95 = "https://docs.nvidia.com/cuda/archive/13.5.0/parallel-thread-execution/index.html"


def render(page: str) -> list:
    """The page with its markup removed and its line breaks kept: a heading's tag becomes `### `, the end of a
    paragraph, list item, table cell or division ends a line, and a run of blank lines becomes one empty line."""
    s = re.sub(r"(?is)<(script|style)\b.*?</\1>", "", page)
    s = re.sub(r"(?s)<!--.*?-->", "", s)
    s = re.sub(r"(?i)<h[1-6]\b[^>]*>", "### ", s)
    s = re.sub(r"(?i)</(?:li|p|td|th|div)\s*>", "\n", s)
    s = html.unescape(re.sub(r"(?s)<[^>]+>", "", s))
    out = []
    for line in s.split("\n"):
        if line.strip():
            out.append(line)
        elif not out or out[-1] != "":
            out.append("")
    return out


def page(arg: str, url: str) -> str:
    if arg:
        return Path(arg).read_text(encoding="utf-8")
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req) as r:
        return r.read().decode("utf-8")


def main() -> None:
    args = sys.argv[1:] + [""] * 3
    out = Path(args[0]) if args[0] else HERE / "ptx-isa-9.4.txt"
    v94, v95 = render(page(args[1], PAGE94)), render(page(args[2], PAGE95))
    lines = [""] + v94
    for line in (HERE / "addendum-9.5.txt").read_text(encoding="utf-8").split("\n"):
        m = re.fullmatch(r"@@ 9\.5 (\d+) (\d+)", line)
        lines += v95[int(m[1]) - 1:int(m[1]) - 1 + int(m[2])] if m else [line]
    text = "\n".join(lines)
    out.write_text(text, encoding="utf-8")
    print(f"wrote {out}: {len(lines) - 1} lines, sha256 {hashlib.sha256(text.encode()).hexdigest()}")


if __name__ == "__main__":
    main()
