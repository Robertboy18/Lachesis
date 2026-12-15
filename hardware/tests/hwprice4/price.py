"""HWPRICE4: inputs, launch parameters and summary for pricing E-reacquire on fa4-clc-causal (see README.md).

`prepare <repo> <out> <shapes>` writes the arms' PTX, `witness.hpp` and `inputs.json`; `summarize <out>` writes
`summary.md` and `result.json` from the builds and timings under `<out>`.
"""
import csv
import difflib
import hashlib
import importlib.util
import json
import math
import re
import statistics
import struct
import sys
from collections import Counter
from datetime import datetime
from pathlib import Path

ID = "fa4-clc-causal"
KERNEL = "kernels/in-scope/fa4-clc-causal.ptx"
INDEX = "kernels/in-scope/index.json"
TOOL = "tools/kernels.py"
# The two texts at HWPRICE4's base (8d0177d6c): the stored corpus text, and tools/kernels.py's build of the same entry
# with the E-reacquire edit removed, which equals the stored text with that edit's six patches reversed.
SHA = {"E": "3d8b56ccc5a14a1dfb7a748b85b310c136ed2815b54025659ee5c602825b91cf",
       "B": "401f2ed5b5b3863dfb85c4e15814aed7cc34fe740be984f5470df89f3462ca0e"}
# Arms: B the corpus text without E-reacquire, E the corpus text. H, T: cheaper forms the model loads. X, XF: diagnostics
# the model refuses by name (D113, a .relaxed wait), timed only to separate the acquire's cost from the probe's.
ARMS = ("B", "E", "H", "W", "T", "X", "XF")
TIMED = ("E", "R", "H", "W", "T", "X", "XF")  # each against its adjacent B batch; R is B's cubin loaded as a second module
WAIT = "mbarrier.try_wait.parity.acquire.cta.shared::cta.b64"
BLOCK = re.compile(r"^\t\{ \.reg \.pred %rq; (RQ_\d+): " + re.escape(WAIT)
                   + r" %rq, \[(%r\d+)(?:\+(\d+))?\], (%r\d+); @!%rq bra \1; \} (mbarrier\.arrive\.expect_tx\.\S+ .*)$")
EMPTY_WAIT = re.compile(r"^\s*mbarrier\.try_wait\.parity\.shared\.b64 P1, \[(%r\d+)\], (%r\d+), 10000000;\s*$")
# Every parameter word the kernel loads, as (parameter, byte offset): the scheduler's eight, the two lengths, the LSE
# pointer and strides and the scale; the four tensor maps are taken by address (mov.b64).
LOADS = {(0, 0), (1, 0), (4, 0), (4, 24), (4, 32), (9, 0), (14, 0), (15, 0), (17, 0), (26, 0),
         *((p, o) for p in (18, 20, 22, 24) for o in (0, 4, 8))}
MAPS = (5, 6, 7, 8)  # Q, K, V, O
SCALE = 0.125  # the capture's softmax scale; parameter 9 is scale * log2(e) (the kernel's LSE is (p9*max + lg2 sum) * ln 2)
SMS, LPT_TILES_PER_SM, L2_BYTES = 148, 2.25, 50 * 1024 * 1024
# name: (batch, heads, seqlen_q, seqlen_k, launches per timed batch)
SHAPES = {"release": (1, 1, 512, 768, 128), "lpt": (1, 8, 8192, 8192, 16), "large": (4, 32, 8192, 8192, 4)}


def sha(text):
    return hashlib.sha256(text.encode("latin-1")).hexdigest()


def reacquire(entry):
    edits = [e for e in entry["edits"] if e.get("reason", "").startswith("E-reacquire:")]
    if len(edits) != 1 or len(edits[0]["patches"]) != 6:
        raise ValueError("expected one E-reacquire edit with six patches in the index entry")
    return edits[0]


def texts(repo):
    """E (the stored text) and B (E without E-reacquire), and how B was obtained."""
    index = json.loads((repo / INDEX).read_text())
    entry, = [k for k in index["kernels"] if k["id"] == ID]
    edit = reacquire(entry)
    stored = (repo / KERNEL).read_text(encoding="latin-1")
    base = stored
    for patch in edit["patches"]:
        if base.count(patch["new"]) != 1 or not patch["new"].endswith(patch["old"].lstrip("\t")):
            raise ValueError(f"E-reacquire patch not found once in the stored text: {patch['old'][:70]!r}")
        base = base.replace(patch["new"], patch["old"])
    method = "stored text with the six E-reacquire patches reversed"
    if Path(entry["source"]).expanduser().exists():
        spec = importlib.util.spec_from_file_location("kernels", repo / TOOL)
        kernels = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(kernels)
        built, _, _ = kernels.make(entry)
        without = dict(entry, edits=[e for e in entry["edits"] if e is not edit])
        rebuilt, _, _ = kernels.make(without)
        if built != stored or rebuilt != base:
            raise ValueError("tools/kernels.py's build differs from the stored text or from its reversal")
        method = "tools/kernels.py build of the index entry without E-reacquire (equal to the reversal)"
    return stored, base, edit, method


def instr_dest(line):
    """The register an instruction line writes first, if any (its first operand)."""
    m = re.match(r"^\s*(?:@!?%\w+\s+)?[a-z][\w.:]*\s+(%\w+)", line)
    return m[1] if m else None


def arms(stored, base, edit):
    """Each arm's text, and the six sites."""
    lines = base.splitlines(keepends=True)
    variants = {arm: list(lines) for arm in ARMS}
    sites = []
    for patch in edit["patches"]:
        block = BLOCK.match(patch["new"].rstrip("\n"))
        if not block:
            raise ValueError(f"unexpected E-reacquire block: {patch['new'][:90]!r}")
        label, full_reg, full_off, parity, _ = block.groups()
        where = [i for i, line in enumerate(lines) if line == patch["old"]]
        if len(where) != 1:
            raise ValueError(f"{label}: the expect_tx line is not unique in B")
        at = where[0]
        full = f"[{full_reg}{'+' + full_off if full_off else ''}]"
        prefix = patch["new"][:len(patch["new"]) - len(patch["old"].lstrip("\t"))]
        variants["E"][at] = patch["new"]
        variants["T"][at] = prefix.replace("mbarrier.try_wait.", "mbarrier.test_wait.") + patch["old"].lstrip("\t")
        relaxed = prefix.replace(".acquire.cta.", ".relaxed.cta.")
        variants["X"][at] = relaxed + patch["old"].lstrip("\t")
        variants["XF"][at] = relaxed.replace(f"bra {label}; }}", f"bra {label}; fence.acquire.cta; }}") \
            + patch["old"].lstrip("\t")
        # H: the same acquiring wait, by every lane of the load warp, before the site's own EMPTY wait (the nearest
        # earlier inline wait whose parity is the block's), at the start of that wait's "// begin inline asm" line.
        empty = None
        for i in range(at - 1, max(at - 40, 0), -1):
            m = EMPTY_WAIT.match(lines[i])
            if m:
                empty = (i, m[1], m[2])
                break
            if re.match(r"^\s*\$L__\w+:", lines[i]) or "mbarrier.arrive.expect_tx" in lines[i]:
                break
        if empty is None or empty[2] != parity:
            raise ValueError(f"{label}: no EMPTY wait with parity {parity} in the site's straight-line block")
        begin = empty[0] - 4
        if lines[begin].strip() != "// begin inline asm" or lines[begin + 1].strip() != "{":
            raise ValueError(f"{label}: unexpected inline-asm shape before the EMPTY wait")
        for line in lines[begin:at]:
            if instr_dest(line) in (full_reg, parity) or re.match(r"^\s*\$L__\w+:", line):
                raise ValueError(f"{label}: {full_reg} or {parity} written, or a label, between EMPTY wait and site")
        hoisted = prefix.replace(label, "RQH_" + label[3:]).rstrip(" ")
        variants["H"][begin] = hoisted + " " + lines[begin].lstrip("\t")
        # W: the same wait, every lane of the load warp, right after the EMPTY wait, at the start of the elect.sync line.
        elects = [i for i in range(empty[0], at) if re.match(r"^\s*elect\.sync\s", lines[i])]
        if len(elects) != 1:
            raise ValueError(f"{label}: expected one elect.sync between the EMPTY wait and the site")
        variants["W"][elects[0]] = prefix.replace(label, "RQW_" + label[3:]) + lines[elects[0]].lstrip("\t")
        sites.append({"label": label, "line": at + 1, "full": full, "parity": parity,
                      "empty_wait_line": empty[0] + 1, "empty": f"[{empty[1]}]", "hoisted_to_line": begin + 1,
                      "warp_wide_line": elects[0] + 1})
    out = {arm: "".join(text) for arm, text in variants.items()}
    if out["E"] != stored or out["B"] != base:
        raise ValueError("arm E is not the stored text")
    for arm, text in out.items():
        changed = sum(a != b for a, b in zip(text.splitlines(), base.splitlines()))
        if arm != "B" and (changed != 6 or text.count("\n") != base.count("\n")):
            raise ValueError(f"arm {arm} differs from B in {changed} lines, not the six sites")
    return out, sites


def params_of(ptx):
    """The entry's name and its parameters, in order: (index, size, alignment)."""
    entry, = re.findall(r"^\.visible \.entry (\w+)\(", ptx, re.M)
    head = ptx[ptx.index(entry + "("):ptx.index(")", ptx.index(entry + "("))]
    out = []
    for m in re.finditer(r"\.param (?:\.align (\d+) \.b8 (\w+)\[(\d+)\]|\.(u32|f32) (\w+))", head):
        name = m[2] or m[5]
        size, align = (int(m[3]), int(m[1])) if m[2] else (4, 4)
        index = int(name.rsplit("_param_", 1)[1])
        if index != len(out):
            raise ValueError("parameters out of order")
        out.append((index, size, align))
    loads = {(int(p), int(o or 0)) for p, o in re.findall(re.escape(entry) + r"_param_(\d+)(?:\+(\d+))?\]", ptx)}
    taken = {int(p) for p in re.findall(r"mov\.b64\s+%rd\d+, " + re.escape(entry) + r"_param_(\d+);", ptx)}
    if loads != LOADS or taken != set(MAPS) or len(out) != 30:
        raise ValueError(f"the entry's parameter census changed: loads {sorted(loads - LOADS)} {sorted(LOADS - loads)}")
    return entry, out


def divmod_v2(d):
    """FastDivmodDivisorV2 as the kernel decodes it: q = (hi + ((n - hi) >> s1)) >> s2, hi = mulhi(m, n)."""
    l = (d - 1).bit_length()
    return d, ((1 << 32) * ((1 << l) - d) // d + 1) & 0xFFFFFFFF, min(l, 1), max(l - 1, 0)


def fdiv(n, div):
    d, m, s1, s2 = div
    hi = (m * n) >> 32
    return (hi + (((n - hi) & 0xFFFFFFFF) >> s1)) >> s2


def scheduler(batch, heads, seqlen_q, seqlen_k):
    """SingleTileLPTScheduler.Params.create at upstream b038b497, and the grid, checked by decoding every tile index the
    way the kernel does (K:249-283) into a distinct (block, head, batch)."""
    blocks = -(-seqlen_q // 256)
    tiles = blocks * heads * batch
    if tiles <= LPT_TILES_PER_SM * SMS:  # select_lpt_global: dense causal one-CTA CLC, at most 2.25 tiles per SM
        swizzle = heads * batch
    else:
        one_head = seqlen_k * (128 + 128) * 2
        swizzle = 1 if L2_BYTES < one_head else 1 << ((L2_BYTES // one_head).bit_length() - 1)
    quotient, remainder = divmod(heads * batch, swizzle)
    p = {"num_block": blocks, "num_head": heads, "l2_minor": swizzle, "num_hb_quotient": quotient,
         "num_head_divmod": divmod_v2(heads), "l2_minor_divmod": divmod_v2(swizzle),
         "l2_major_divmod": divmod_v2(swizzle * blocks), "l2_minor_residual_divmod": divmod_v2(max(remainder, 1)),
         "lpt_global": tiles <= LPT_TILES_PER_SM * SMS}
    seen = set()
    for t in range(tiles):
        bidhb = fdiv(t, p["l2_major_divmod"])
        offset = t - bidhb * p["l2_major_divmod"][0]
        div = p["l2_minor_divmod"] if bidhb < quotient else p["l2_minor_residual_divmod"]
        block = fdiv(offset, div)
        hb = bidhb * swizzle + offset - block * div[0]
        b = fdiv(hb, p["num_head_divmod"])
        seen.add((blocks - 1 - block, hb - b * heads, b))
    if seen != {(x, h, b) for x in range(blocks) for h in range(heads) for b in range(batch)}:
        raise ValueError("the scheduler parameters do not decode the grid's tiles one to one")
    return p, (blocks, heads, batch)


def param_bytes(params, shape):
    batch, heads, seqlen_q, seqlen_k = shape
    sched, grid = scheduler(*shape)
    blob = {index: bytearray(size) for index, size, _ in params}

    def put(index, offset, fmt, value):
        struct.pack_into("<" + fmt, blob[index], offset, value)

    put(0, 0, "i", seqlen_q)
    put(1, 0, "i", seqlen_k)
    put(4, 24, "q", seqlen_q)  # LSE (batch, head, row), row-contiguous: head stride, then batch stride
    put(4, 32, "q", heads * seqlen_q)
    put(9, 0, "f", SCALE * math.log2(math.e))
    put(14, 0, "i", sched["num_block"])
    put(15, 0, "i", sched["num_head"])
    put(17, 0, "i", sched["l2_minor"])
    put(26, 0, "i", sched["num_hb_quotient"])
    for index, key in ((18, "num_head_divmod"), (20, "l2_minor_divmod"), (22, "l2_major_divmod"),
                       (24, "l2_minor_residual_divmod")):
        d, m, s1, s2 = sched[key]
        put(index, 0, "I", d)
        put(index, 4, "I", m)
        put(index, 8, "B", s1)
        put(index, 9, "B", s2)
    return blob, sched, grid


def check_witness(repo, entry, params):
    """The corpus witness (q = kv = 512, grid 2) gives the same scheduler and length words as this encoder."""
    spec, = [s for s in json.loads((repo / "Lachesis/Tools/Corpus/specs/inscope-witnesses.json").read_text())["specs"]
             if s["id"] == ID]
    blob, _, grid = param_bytes(params, (1, 1, 512, 512))
    if list(grid) != spec["launch"]["grid"]:
        raise ValueError("grid differs from the corpus witness")
    for name, value in spec["launch"]["params"].items():
        index = int(name.rsplit("_param_", 1)[1])
        fields = value["fields"] if isinstance(value, dict) else [{"offset": 0, "bytes": 4, "value": value}]
        for f in fields:
            if isinstance(f["value"], dict) or index in (4, 9):
                continue  # the LSE pointer and strides (one head) and the scale are not scheduler words
            got = int.from_bytes(blob[index][f["offset"]:f["offset"] + f["bytes"]], "little")
            if got != f["value"]:
                raise ValueError(f"param {index}+{f['offset']}: {got} != witness {f['value']}")
    if spec["launch"]["block"] != [512, 1, 1] or spec["launch"]["cluster"] != [1, 1, 1]:
        raise ValueError("the corpus witness's block or cluster changed")
    return spec["launch"]["dyn_shared_bytes"]


def header(entry, params, shapes, threads, shared):
    rows = []
    for name in shapes:
        batch, heads, seqlen_q, seqlen_k, launches = SHAPES[name]
        blob, sched, grid = param_bytes(params, (batch, heads, seqlen_q, seqlen_k))
        data = ", ".join(f"0x{b:02x}" for index, _, _ in params for b in blob[index])
        rows.append(f"    {{\"{name}\", {batch}, {heads}, {seqlen_q}, {seqlen_k}, {launches}, "
                    f"{{{', '.join(map(str, grid))}}}, {{{data}}}}}")
    sizes = ", ".join(str(size) for _, size, _ in params)
    return (f"// Generated by price.py prepare: {ID}'s entry, its {len(params)} parameters and the shapes.\n"
            f"inline constexpr const char* kEntry = \"{entry}\";\n"
            f"inline constexpr unsigned kParams = {len(params)}, kParamBytes = {sum(s for _, s, _ in params)};\n"
            f"inline constexpr unsigned kParamSize[kParams]{{{sizes}}};\n"
            f"inline constexpr unsigned kMapParam[4]{{{', '.join(map(str, MAPS))}}};  // Q, K, V, O\n"
            f"inline constexpr unsigned kLseParam = 4, kThreads = {threads}, kShared = {shared};\n"
            f"inline constexpr double kScale = {SCALE!r};\n"
            "struct Shape {\n    const char* name;\n    unsigned batch, heads, seqlenQ, seqlenK, launches, grid[3];\n"
            "    unsigned char params[kParamBytes];\n};\n"
            f"inline constexpr Shape kShapes[]{{\n" + ",\n".join(rows) + "\n};\n")


def prepare(repo, out, shapes):
    for name in shapes:
        if name not in SHAPES:
            raise ValueError(f"unknown shape {name}; known: {', '.join(SHAPES)}")
    stored, base, edit, method = texts(repo)
    texts_by_arm, sites = arms(stored, base, edit)
    for arm, text in texts_by_arm.items():
        (out / f"{arm}.ptx").write_text(text, encoding="latin-1")
    entry, params = params_of(stored)
    shared = check_witness(repo, entry, params)
    threads, = re.findall(r"^\.reqntid (\d+), 1, 1$", stored, re.M)
    (out / "witness.hpp").write_text(header(entry, params, shapes, int(threads), shared))
    manifest = {
        "kernel": KERNEL, "b_from": method, "sites": sites,
        "sha256": {arm: sha(text) for arm, text in texts_by_arm.items()},
        "sha256_at_hwprice4_base": SHA,
        "same_texts_as_hwprice4_base": sha(stored) == SHA["E"] and sha(base) == SHA["B"],
        "input_sha256": {path: hashlib.sha256((repo / path).read_bytes()).hexdigest() for path in (KERNEL, INDEX)},
        "shapes": {name: dict(zip(("batch", "heads", "seqlen_q", "seqlen_k", "launches_per_batch"), SHAPES[name]),
                              scheduler={k: v for k, v in scheduler(*SHAPES[name][:4])[0].items()},
                              grid=scheduler(*SHAPES[name][:4])[1]) for name in shapes},
    }
    (out / "inputs.json").write_text(json.dumps(manifest, indent=2) + "\n")
    print(f"prepared arms {', '.join(ARMS)} at {len(sites)} sites; B from {method}; "
          f"texts as at HWPRICE4's base: {manifest['same_texts_as_hwprice4_base']}")


# ---- summary ----

SASS = re.compile(r"^\s*/\*([\da-f]+)\*/\s+(.*?)\s*;\s*/\* (0x[\da-f]+) \*/\s*\n\s*/\* (0x[\da-f]+) \*/\s*$", re.M | re.I)
FENCE_LIKE = re.compile(r"^(MEMBAR|FENCE|CCTL|ERRBAR|CGAERRBAR|CCTLL|MEMBAR\.\w+)")


def sass_rows(path):
    listing = path.read_text()
    rows = SASS.findall(listing)
    if not rows or len(rows) != len(re.findall(r"^\s*/\*[\da-f]+\*/\s", listing, re.M | re.I)):
        raise ValueError(f"{path}: incomplete cuobjdump instruction decoding")
    return [(addr, text) for addr, text, _, _ in rows]


def opcode(text):
    words = text.split()
    return words[1] if words[0].startswith("@") else words[0]


def sass_metrics(path, log):
    rows = sass_rows(path)
    text = log.read_text()
    regs = re.findall(r"Used (\d+) registers", text)
    spills = re.findall(r"(\d+) bytes spill stores, (\d+) bytes spill loads", text)
    ops = Counter(opcode(t) for _, t in rows)
    # The uniform datapath's own instructions (U-prefixed, not the uniform-issued tensor and TMEM units U[T]...) against
    # the rest, and the moves from vector to uniform registers: where a loop's bookkeeping runs.
    uniform = sum(n for op, n in ops.items() if op.startswith("U") and not op.startswith(("UTMA", "UTC", "UBLKCP")))
    return {"instructions": len(rows), "opcodes": dict(sorted(ops.items())),
            "registers": int(regs[-1]) if regs else None,
            "spill_bytes": [int(spills[-1][0]), int(spills[-1][1])] if spills else None,
            "uniform": uniform, "r2ur": ops.get("R2UR", 0), "nonuniform": len(rows) - uniform}


# An arrive with a transaction count in a register (`mbarrier.arrive.expect_tx`; the `.RED` forms are expect_tx alone).
ARRIVE_TX = re.compile(r"^(?:@!?U?P\w+\s+)?SYNCS\.ARRIVE\.TRANS64(?!\S*\.RED)\S*\s+.*,\s*(?!RZ$)\S+$")


def site_windows(path, before=24, after=4):
    """A window around each arrive that carries a transaction count (the refill sites' expect_tx, and the launch-control
    request's), in instruction order: the six sites' SASS, whatever the hunks of the whole-listing diff merge."""
    rows = sass_rows(path)
    marks = [i for i, (_, text) in enumerate(rows) if ARRIVE_TX.match(text)]
    return [[f"{'>' if j == i else ' '} {rows[j][0]}  {rows[j][1]}" for j in range(max(i - before, 0),
                                                                               min(i + after + 1, len(rows)))]
            for i in marks]


def sass_diff(base_path, arm_path, context=4):
    """The arm's SASS against B's, by opcode with modifiers: each changed hunk with context, and its inserted opcodes."""
    base, arm = sass_rows(base_path), sass_rows(arm_path)
    a, b = [opcode(t) for _, t in base], [opcode(t) for _, t in arm]
    hunks = []
    for group in difflib.SequenceMatcher(None, a, b, autojunk=False).get_grouped_opcodes(context):
        lines, inserted, removed = [], [], []
        for tag, i1, i2, j1, j2 in group:
            for i in range(i1, i2) if tag in ("delete", "replace") else ():
                lines.append(f"- {base[i][0]}  {base[i][1]}")
                removed.append(a[i])
            for j in range(j1, j2):
                if tag == "equal":
                    lines.append(f"  {arm[j][0]}  {arm[j][1]}")
                elif tag in ("insert", "replace"):
                    lines.append(f"+ {arm[j][0]}  {arm[j][1]}")
                    inserted.append(b[j])
        hunks.append({"inserted": inserted, "removed": removed, "text": lines})
    return hunks


def t975(df):
    return 1.959964 + 2.37 / df + 2.8 / df ** 2  # Student's t 0.975 quantile, within 1e-3 for df >= 10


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
    return {"n": n, "mean": mean, "sd": sd, "mean_ci95": [mean - half, mean + half], "median": statistics.median(ratios),
            "median_ci95": median_interval(ratios), "p10_p90": [deciles[0], deciles[-1]], "lag1_autocorrelation": lag1}


def timing(path):
    with path.open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    if not rows or [int(r["round"]) for r in rows] != list(range(len(rows))):
        raise ValueError(f"{path}: incomplete timing rounds")
    out = {}
    for arm in [c[:-3] for c in rows[0] if c.endswith("_us") and not c.endswith("_base_us")]:
        base = [float(r[f"{arm}_base_us"]) for r in rows]
        own = [float(r[f"{arm}_us"]) for r in rows]
        if not all(math.isfinite(v) and v > 0 for v in base + own):
            raise ValueError(f"{path}: invalid event times")
        out[arm] = {"ratios": [x / y for x, y in zip(own, base)], "median_us": statistics.median(own),
                    "base_median_us": statistics.median(base)}
    result = {"rounds": len(rows)}
    aa = describe(out["R"]["ratios"])
    for arm, data in out.items():
        stats = describe(data["ratios"])
        stats.update(median_us=data["median_us"], base_median_us=data["base_median_us"])
        lo, hi = stats["mean_ci95"]
        stats["resolves_1pct"] = (hi - lo) / 2 <= 0.005
        if arm != "R":
            stats["free_within_1pct"] = hi <= 1.01 and aa["mean_ci95"][0] >= 0.99 and aa["mean_ci95"][1] <= 1.01
            stats["cost_beyond_aa"] = lo > aa["mean_ci95"][1]
        if arm != "R":  # each round's ratio over that round's A/A ratio: the price net of a module switch
            stats["over_R"] = describe([v / r for v, r in zip(data["ratios"], out["R"]["ratios"])])
        if arm not in ("E", "R"):  # each round's ratio over that round's E ratio: is the variant cheaper than E?
            stats["over_E"] = describe([v / e for v, e in zip(data["ratios"], out["E"]["ratios"])])
        result[arm] = stats
    return result


def clocks(run):
    marks = dict(re.findall(r"^(timed_from|timed_to)=([\d.]+)$", (run / "timing.log").read_text(), re.M))
    start, end = float(marks["timed_from"]), float(marks["timed_to"])
    samples = []
    with (run / "gpu-samples.csv").open(newline="") as stream:
        for row in csv.reader(stream, skipinitialspace=True):
            try:  # timestamp (local time), SM clock, memory clock, temperature, power, clock-event reasons
                samples.append((datetime.strptime(row[0], "%Y/%m/%d %H:%M:%S.%f").timestamp(), float(row[1]), row[5]))
            except (ValueError, IndexError):
                continue
    covering = [s for s in samples if s[0] <= start][-1:] + [s for s in samples if start < s[0] <= end]
    if not covering:
        raise ValueError("no GPU sample at or before the timed rounds")
    sm = [s[1] for s in covering]
    return {"samples": len(covering), "sm_clock_mhz": [min(sm), max(sm)],
            "nonzero_event_reasons": sorted({s[2] for s in covering if not re.fullmatch(r"0x0+", s[2])})}


def fmt(interval):
    return f"[{interval[0]:.4f}, {interval[1]:.4f}]"


def summarize(out):
    inputs = json.loads((out / "inputs.json").read_text())
    valid, rows = True, []
    lines = ["# HWPRICE4: E-reacquire on fa4-clc-causal", "",
             f"Sites (E's lines): {', '.join(str(s['line']) for s in inputs['sites'])}; B from {inputs['b_from']}; "
             f"texts as at HWPRICE4's base: {inputs['same_texts_as_hwprice4_base']}.",
             "Arms: E the corpus text; B without E-reacquire; R B's cubin as a second module (A/A); H the acquiring wait "
             "hoisted before each site's EMPTY wait, every lane of the load warp; W the same wait, every lane, right after the EMPTY wait; T test_wait for try_wait; "
             "X, XF diagnostics the model refuses (D113): .relaxed, and .relaxed plus fence.acquire.cta.", ""]
    for tool in sorted(out.glob("tool-*")):
        release = next(l for l in (tool / "version.txt").read_text().splitlines() if "release " in l)
        lines += [f"## {tool.name}: {release}", ""]
        row = {"tool": tool.name, "version": release, "builds": {}, "sass": {}, "timing": {}}
        rows.append(row)
        status = {arm: (tool / f"{arm}.status").read_text().strip() for arm in ARMS}
        row["builds"] = status
        built = [arm for arm in ARMS if status[arm] == "ok"]
        if any(state != "ok" for state in status.values()):
            lines += [f"Builds not ok: {', '.join(f'{arm}: {state}' for arm, state in status.items() if state != 'ok')}", ""]
            valid = False
        if "B" not in built or "E" not in built:
            continue
        metrics = {arm: sass_metrics(tool / f"{arm}.sass", tool / f"{arm}.ptxas.log") for arm in built}
        windows = {arm: site_windows(tool / f"{arm}.sass") for arm in built}
        for arm in built:
            with (tool / f"sites-{arm}.txt").open("w") as f:
                for n, window in enumerate(windows[arm], 1):
                    f.write(f"== arrive with a transaction count {n} of {len(windows[arm])} (marked >)\n" + "\n".join(window) + "\n\n")
        b = metrics["B"]
        lines += [f"B: {b['instructions']} instructions, {b['registers']} registers, spill bytes (stores, loads) "
                  f"{b['spill_bytes']}, {b['uniform']} uniform-datapath, {b['r2ur']} R2UR; "
                  f"{len(windows['B'])} arrives with a transaction count (`{tool.name}/sites-B.txt`).",
                  "Static SASS, each arm against B (instructions, registers, spills, opcodes added or removed):"]
        for arm in built[1:]:
            base, own = metrics["B"], metrics[arm]
            delta = {op: own["opcodes"].get(op, 0) - base["opcodes"].get(op, 0)
                     for op in sorted(base["opcodes"].keys() | own["opcodes"].keys())
                     if own["opcodes"].get(op, 0) != base["opcodes"].get(op, 0)}
            hunks = sass_diff(tool / "B.sass", tool / f"{arm}.sass")
            inserted = Counter(op for h in hunks for op in h["inserted"])
            fences = sorted({op for op in inserted if FENCE_LIKE.match(op)} | {op for op in delta if FENCE_LIKE.match(op)})
            row["sass"][arm] = {"instructions": [base["instructions"], own["instructions"]],
                                "registers": [base["registers"], own["registers"]],
                                "spill_bytes": [base["spill_bytes"], own["spill_bytes"]],
                                "uniform": [base["uniform"], own["uniform"]], "r2ur": [base["r2ur"], own["r2ur"]],
                                "opcode_delta": delta, "hunks": len(hunks), "inserted_in_hunks": dict(inserted),
                                "fence_like": fences, "arrive_windows": len(windows[arm])}
            with (tool / f"sass-diff-{arm}.txt").open("w") as f:
                for n, h in enumerate(hunks, 1):
                    f.write(f"== hunk {n}: inserted {' '.join(h['inserted']) or '-'}; removed {' '.join(h['removed']) or '-'}\n")
                    f.write("\n".join(h["text"]) + "\n\n")
            lines.append(f"- {arm}: {base['instructions']} -> {own['instructions']} instructions; registers "
                         f"{base['registers']} -> {own['registers']}; spill bytes {base['spill_bytes']} -> {own['spill_bytes']}; "
                         f"uniform-datapath {base['uniform']} -> {own['uniform']}, R2UR {base['r2ur']} -> {own['r2ur']}; "
                         f"fence-like opcodes added: {', '.join(fences) or 'none'}; opcode delta {delta or 'none'}; "
                         f"{len(hunks)} changed hunks (`{tool.name}/sass-diff-{arm}.txt`); each site's window in "
                         f"`{tool.name}/sites-{arm}.txt` beside `sites-B.txt`.")
        lines.append("")
        for run in sorted(tool.glob("run-*")):
            shape = run.name[4:]
            state = (run / "timing.status").read_text().strip()
            checks = "; ".join((run / "checks.txt").read_text().split("\n")).strip("; ") \
                if (run / "checks.txt").exists() else "no checks file"
            if state != "ok":
                lines += [f"### {shape}: {state}", "", f"Checks: {checks}", ""]
                valid = False
                continue
            try:
                result = timing(run / "timing.csv")
            except (OSError, ValueError, KeyError) as error:
                lines += [f"### {shape}: timing rejected: {error}", ""]
                valid = False
                continue
            try:
                gpu = clocks(run)
            except (OSError, ValueError, KeyError) as error:
                gpu = {"unavailable": str(error)}
            result["gpu"] = gpu
            row["timing"][shape] = result
            lines += [f"### {shape}: {result['rounds']} rounds", "",
                      f"Checks: {checks}",
                      "GPU: " + (gpu.get("unavailable") or f"SM clock {gpu['sm_clock_mhz'][0]:g}-{gpu['sm_clock_mhz'][1]:g} "
                                 f"MHz in {gpu['samples']} samples; clock-event reasons "
                                 f"{', '.join(gpu['nonzero_event_reasons']) or 'none'}"), "",
                      "| arm | B median us | arm median us | arm/B mean (95% CI) | sd | median (95% CI) | p10-p90 | lag-1 | "
                      "resolves 1% | free within 1% | cost beyond A/A | over R (A/A), mean (95% CI) | over E, mean (95% CI) |",
                      "|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
            for arm in [a for a in TIMED if a in result]:
                s = result[arm]
                over = {key: f"{s[key]['mean']:.4f} {fmt(s[key]['mean_ci95'])}" if key in s else "-"
                        for key in ("over_R", "over_E")}
                lines.append(f"| {arm} | {s['base_median_us']:.3f} | {s['median_us']:.3f} | {s['mean']:.4f} "
                             f"{fmt(s['mean_ci95'])} | {s['sd']:.4f} | {s['median']:.4f} {fmt(s['median_ci95'])} | "
                             f"{fmt(s['p10_p90'])} | {s['lag1_autocorrelation']:+.2f} | {s['resolves_1pct']} | "
                             f"{s.get('free_within_1pct', '-')} | {s.get('cost_beyond_aa', '-')} | {over['over_R']} | "
                             f"{over['over_E']} |")
            lines.append("")
    (out / "result.json").write_text(json.dumps({"inputs": inputs, "tools": rows}, indent=2) + "\n")
    (out / "summary.md").write_text("\n".join(lines) + "\n")
    return valid


if __name__ == "__main__":
    action, *rest = sys.argv[1:]
    if action == "prepare":
        prepare(Path(rest[0]), Path(rest[1]), rest[2].split())
    elif action == "summarize":
        sys.exit(0 if summarize(Path(rest[0])) else 1)
    else:
        raise SystemExit(f"unknown action: {action}")
