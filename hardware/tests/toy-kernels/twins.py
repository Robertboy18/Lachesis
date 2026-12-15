#!/usr/bin/env python3
"""The broken copies' launchable forms, made from the proved texts. Usage: twins.py PTXDIR (extract.py's output).

Each litmus twin of the ring or copy kernel differs from its right litmus copy by a few lines; that difference
(difflib's, on whitespace-normalized lines) is applied to the proved Lean text, each replaced or deleted block found
exactly once there (with the fewest preceding lines that make it unique), each insertion after a two-line anchor found exactly once: `twin-<litmus twin>.ptx`, an entry with
the Lean text's parameters, so it runs at any block and round count. The counter's litmus copies use integer adds where
`LastArriver.text` uses `add.rn.f32`, so its six twins are the same one-line edits written out (`COUNTER`), each
checked to apply once. `delay` variants add a `%clock64` spin of D cycles before one line (the writer's store, or the
reader's load), and nothing else: `twin-<name>-delay<D>.ptx`."""
import difflib, os, re, sys

D = sys.argv[1]
norm = lambda l: " ".join(l.split())


def code(path):
    t = open(path).read()
    body = t[t.index("{", t.index(".entry")) + 1:t.rindex("}")]
    return [l for l in body.splitlines() if l.strip() and not l.strip().startswith((".reg", ".shared", ".local"))]


def apply(text, right, twin, name):
    lines = text.splitlines()
    nl = [norm(l) for l in lines]
    ops = difflib.SequenceMatcher(None, [norm(l) for l in right], [norm(l) for l in twin], autojunk=False).get_opcodes()
    edits = []  # (start, end, new lines) in the Lean text
    for tag, i1, i2, j1, j2 in ops:
        if tag == "equal":
            continue
        new = ["\t" + norm(l) if not l.strip().endswith(":") else norm(l) for l in twin[j1:j2]]
        if tag in ("replace", "delete"):
            blk = [norm(l) for l in right[i1:i2]]
            for c in range(0, 5):  # the fewest preceding right lines that make the block's place unique
                ctx = [norm(l) for l in right[max(i1 - c, 0):i1]]
                hits = [k for k in range(len(nl)) if nl[k:k + len(ctx) + len(blk)] == ctx + blk]
                if len(hits) == 1:
                    break
            if len(hits) != 1:
                raise SystemExit(f"{name}: block {blk} found {len(hits)} times")
            edits.append((hits[0] + len(ctx), hits[0] + len(ctx) + len(blk), new))
        else:  # insert after the two right lines before it
            anc = [norm(l) for l in right[i1 - 2:i1]]
            hits = [k for k in range(len(nl)) if nl[k:k + 2] == anc]
            if len(hits) != 1:
                raise SystemExit(f"{name}: anchor {anc} found {len(hits)} times")
            edits.append((hits[0] + 2, hits[0] + 2, new))
    for s, e, new in sorted(edits, reverse=True):
        lines[s:e] = new
    return "\n".join(lines) + "\n"


def once(text, a, b, name):
    if text.count(a) != 1:
        raise SystemExit(f"{name}: {a!r} occurs {text.count(a)} times")
    return text.replace(a, b)


def delay(text, before, cycles, name, per_cta=False, per_warp=False):
    """A spin of `cycles` on %clock64 just before the line `before` (matched once, whitespace-normalized); with
    `per_cta`, of `cycles * %ctaid.x`, so CTA 0 runs on at once and each later CTA's line comes later; with `per_warp`,
    of `cycles * (%tid.x >> 5)`, so warp 0 (the ring's producer's warp) does not spin."""
    lines = text.splitlines()
    hits = [k for k, l in enumerate(lines) if norm(l) == norm(before)]
    if len(hits) != 1:
        raise SystemExit(f"{name}: {before!r} found {len(hits)} times")
    k = hits[0]
    bound = [f"\tmov.u32 \t%dlc, %ctaid.x;", f"\tmul.wide.u32 \t%dl2, %dlc, {cycles};"] if per_cta else \
        [f"\tmov.u32 \t%dlc, %tid.x;", "\tshr.u32 \t%dlc, %dlc, 5;", f"\tmul.wide.u32 \t%dl2, %dlc, {cycles};"] if per_warp else \
        [f"\tmov.u64 \t%dl2, {cycles};"]
    spin = bound + ["\tmov.u64 \t%dl0, %clock64;", "DLY:", "\tmov.u64 \t%dl1, %clock64;", "\tsub.u64 \t%dl1, %dl1, %dl0;",
                    "\tsetp.lt.u64 \t%dlp, %dl1, %dl2;", "\t@%dlp bra \tDLY;"]
    lines[k:k] = spin
    t = "\n".join(lines) + "\n"
    i = t.index("{", t.index(".entry")) + 1
    return t[:i] + "\n\t.reg .b64 \t%dl0, %dl1, %dl2;\n\t.reg .b32 \t%dlc;\n\t.reg .pred \t%dlp;" + t[i:]


RING = {"lit-ring-kernel-reader-parity-flipped": "lit-ring-kernel-two-rounds",
        "lit-ring-kernel-relaxed-full-arrive": "lit-ring-kernel-two-rounds",
        "lit-ring-kernel-no-barrier-after-init": "lit-ring-kernel-two-rounds",
        "lit-ring-kernel-full-count-two": "lit-ring-kernel-two-rounds",
        "lit-ring-kernel-producer-waits-current-phase": "lit-ring-kernel-two-rounds",
        "lit-ring-kernel-three-rounds-producer-skips-empty-wait": "lit-ring-kernel-three-rounds",
        "lit-ring-kernel-three-rounds-reader-arrives-before-load": "lit-ring-kernel-three-rounds",
        "lit-ring-kernel-three-rounds-relaxed-empty-arrive": "lit-ring-kernel-three-rounds"}
COPY = [f"lit-copy-kernel-{x}" for x in ("relaxed-wait", "no-wait", "wait-parity-1", "no-barrier-after-init",
                                         "expect-tx-32", "no-arrive")]
COUNTER = {  # LastArriver.text's line -> the twin's, as each counter litmus twin changes it
    "atom-cta-scope": ("atom.relaxed.gpu.global.add.s32", "atom.relaxed.cta.global.add.s32"),
    "last-test-minus-two": ("add.s32 \t%r5, %r4, -1;", "add.s32 \t%r5, %r4, -2;"),
    "nc-partial-load": ("ld.global.f32 \t%f3, [%rd9];", "ld.global.nc.f32 \t%f3, [%rd9];"),
    "no-acquire-fence": ("\tfence.acquire.gpu;\n", ""),
    "no-release-fence": ("\tfence.acq_rel.gpu;\n", ""),
    "release-fence-cta-scope": ("fence.acq_rel.gpu;", "fence.acq_rel.cta;")}

out = {}
ring = open(os.path.join(D, "ring.ptx")).read()
for t, r in RING.items():
    out["twin-" + t[4:]] = apply(ring, code(os.path.join(D, r + ".ptx")), code(os.path.join(D, t + ".ptx")), t)
copy = open(os.path.join(D, "copy.ptx")).read()
for t in COPY:
    out["twin-" + t[4:]] = apply(copy, code(os.path.join(D, "lit-copy-kernel.ptx")), code(os.path.join(D, t + ".ptx")), t)
counter = open(os.path.join(D, "counter.ptx")).read()
for k, (a, b) in COUNTER.items():
    out["twin-counter-kernel-" + k] = once(counter, a, b, k)
# Delays: the writer's store in the bar-sync twin; the reader's load after its early arrive in the ring.
nobar = open(os.path.join(D, "bar-nobar.ptx")).read()
for c in (200, 2000, 20000, 200000):
    if c <= 2000:
        out[f"bar-nobar-delay{c}"] = delay(nobar, "st.shared.u32 [s], %r2;", c, "nobar")
    out[f"twin-ring-kernel-three-rounds-reader-arrives-before-load-delay{c}"] = delay(
        out["twin-ring-kernel-three-rounds-reader-arrives-before-load"], "ld.shared.u32 %r15, [%r14];", c, "ring")
# The ring reader's load after its early arrive delayed in warps 1 and up only (a spinning reader in warp 0 would hold
# the producer, its warp-mate, too).
for c in (2000, 20000):
    out[f"twin-ring-kernel-three-rounds-reader-arrives-before-load-warpdelay{c}"] = delay(
        out["twin-ring-kernel-three-rounds-reader-arrives-before-load"], "ld.shared.u32 %r15, [%r14];", c, "ring", per_warp=True)
    out[f"ring-warpdelay{c}"] = delay(ring, "ld.shared.u32 %r15, [%r14];", c, "ring", per_warp=True)
# The counter's writer delayed by CTA: CTA c stores its partial (and so arrives) c * D cycles late.
for t in ("last-test-minus-two", "no-release-fence", "no-acquire-fence", "release-fence-cta-scope"):
    for c in (2000,):
        out[f"twin-counter-kernel-{t}-ctadelay{c}"] = delay(out[f"twin-counter-kernel-{t}"], "st.global.f32 [%rd7], %f1;", c, t, True)
out["counter-ctadelay2000"] = delay(counter, "st.global.f32 [%rd7], %f1;", 2000, "counter", True)
for k, v in out.items():
    open(os.path.join(D, k + ".ptx"), "w").write(v)
print(len(out), "twins")
