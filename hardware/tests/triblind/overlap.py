#!/usr/bin/env python3
"""Which generated programs are already in litmus/ up to renaming.

usage: overlap.py LITMUS_ROOT PROGDIR

A program's canonical form: its launch (grid, block, cluster), its declarations' types, and its thread bodies with
variables, registers and labels renamed in order of first appearance, over every order of its threads (the least
form); comments, `name`/`note`/`records`/`status` lines and the expectation are dropped. Two files match as programs
when the forms are equal, and as tests when their `reads` and `final` lines also agree under the same renaming; and
as shapes when their placement class and each thread's memory and synchronization opcodes (scopes, state-space
spellings, types and operands dropped) agree, threads in any order.
"""
import glob, itertools, os, re, sys

TOK = re.compile(r"%[a-z]+\d+|[A-Za-z_][A-Za-z0-9_]*|\S")


def parse(path):
    hdr = {"grid": "1", "block": "1", "cluster": "1"}
    decls, threads, reads, finals = [], [], [], []
    cur = None
    for line in open(path):
        line = line.rstrip("\n")
        if line.startswith("#") or not line.strip():
            continue
        if line.startswith("  ") and cur is not None:
            cur.append(line.strip())
            continue
        cur = None
        w = line.split()
        if w[0] in ("grid", "block", "cluster"):
            hdr[w[0]] = w[1]
        elif w[0] in ("decl", "local", "directive"):
            decls.append(re.sub(r"\.align \d+ ", "", line))
        elif w[0] == "thread":
            cur = []
            threads.append(((w[1], w[2]), cur))
        elif w[0] == "reads":
            reads.append((int(w[1]), " ".join(w[2:])))
        elif w[0] == "final":
            finals.append(" ".join(w[1:]))
    return hdr, decls, threads, reads, finals


def canon(path):
    hdr, decls, threads, reads, finals = parse(path)
    if len(threads) > 4:
        return None, None
    varnames = set()
    for d in decls:
        m = re.search(r"([A-Za-z_][A-Za-z0-9_]*)\s*(\[[^\]]*\])?\s*(=.*)?;\s*$", d)
        if m:
            varnames.add(m.group(1))
    # an address taken into a register and used only as `[reg]` is the variable itself
    for k, ((cta, tid), body) in enumerate(threads):
        amap = {}
        keep = []
        for l in body:
            m = re.match(r"^mov\.u(?:64|32) (%r[d]?\d+), ([A-Za-z_][A-Za-z0-9_]*);$", l)
            if m and m.group(2) in varnames:
                amap[m.group(1)] = m.group(2)
                continue
            keep.append(l)
        out = []
        for l in keep:
            for reg, v in amap.items():
                l = re.sub(r"\[" + re.escape(reg) + r"\]", "[" + v + "]", l)
            out.append(l)
        threads[k] = ((cta, tid), out)
    best = None
    for perm in itertools.permutations(range(len(threads))):
        ren = {}
        cnt = {}

        def r(tok):
            if tok.startswith("%") and re.match(r"%(r|rd|p|f|rs)\d+$", tok):
                k = re.match(r"%([a-z]+)", tok).group(1)
                if tok not in ren:
                    cnt[k] = cnt.get(k, 0) + 1
                    ren[tok] = "%" + k + "#" + str(cnt[k])
                return ren[tok]
            if tok in varnames:
                ren.setdefault(tok, f"V{len([v for v in ren if not v.startswith('%')])}")
                return ren[tok]
            return tok
        labels = {}
        parts = []
        for j in perm:
            (cta, tid), body = threads[j]
            for l in body:
                m = re.match(r"^([A-Za-z_][A-Za-z0-9_]*):$", l)
                if m:
                    labels.setdefault(m.group(1), f"LBL{len(labels)}")
            parts.append(f"T{cta}.{tid}:" + ";".join(" ".join(r(t) if not t in labels else labels[t] for t in TOK.findall(l)) for l in body))
        dtypes = sorted(re.sub(r"\b(" + "|".join(map(re.escape, varnames)) + r")\b", lambda m: ren.get(m.group(1), "V?"), d) for d in decls) if varnames else sorted(decls)
        form = f"{hdr['grid']}/{hdr['block']}/{hdr['cluster']}|" + "|".join(dtypes) + "||" + "||".join(parts)
        inv = {j: k for k, j in enumerate(perm)}
        out = sorted(f"R{inv[t]}:{v}" for t, v in reads) + sorted(" ".join(ren.get(x, x) for x in TOK.findall(f)) for f in finals)
        cand = (form, form + "##" + ";".join(out))
        if best is None or cand < best:
            best = cand
    return best


MEM = re.compile(r"^(ld|st|atom|red|fence|membar|bar|barrier|mbarrier|cp|elect|shfl|vote)\b")


def shape(path):
    """The looser form: placement class and each thread's memory and synchronization opcodes, scopes, state-space
    spellings, types and operands dropped, threads in any order."""
    hdr, decls, threads, reads, finals = parse(path)
    ctas = {c for (c, t), _ in threads}
    warps = {(c, int(t) // 32) for (c, t), _ in threads}
    place = "cluster" if hdr["cluster"] != "1" else ("grid" if len(ctas) > 1 else ("warp" if len(warps) == 1 else "cta"))
    seqs = []
    for _, body in threads:
        seq = []
        for l in body:
            l = re.sub(r"^@!?%\w+\s+", "", l)
            op = l.split()[0] if l.split() else ""
            if not MEM.match(op):
                continue
            op = re.sub(r"\.(cta|cluster|gpu|sys)(?=\.|$)", "", op)
            op = re.sub(r"\.(shared::cta|shared::cluster|shared|global)(?=\.|$)", "", op)
            op = re.sub(r"\.(u|s|b|f)(8|16|32|64)(?=\.|$)", "", op)
            op = re.sub(r"\.(v2|v4|aligned)(?=\.|$)", "", op)
            op = {"membar.gl": "fence.sc", "membar": "fence.sc", "bar.sync": "barrier.sync", "bar.arrive": "barrier.arrive"}.get(op, op)
            seq.append(op)
        seqs.append(",".join(seq))
    return place + "|" + "|".join(sorted(seqs))


def main():
    root, progdir = sys.argv[1], sys.argv[2]
    known_p, known_t = {}, {}
    for f in glob.glob(os.path.join(root, "*", "*.litmus")):
        try:
            p, t = canon(f)
        except Exception:
            continue
        if p:
            known_p.setdefault(p, f); known_t.setdefault(t, f)
    known_s = {}
    for f in glob.glob(os.path.join(root, "*", "*.litmus")):
        try:
            known_s.setdefault(shape(f), f)
        except Exception:
            continue
    hits_s = 0
    hits_p = hits_t = total = 0
    for f in sorted(glob.glob(os.path.join(progdir, "*.litmus"))):
        p, t = canon(f)
        total += 1
        sh = shape(f)
        if sh in known_s:
            hits_s += 1
            print(f"shape\t{os.path.basename(f)}\t{os.path.relpath(known_s[sh], root)}")
        if p in known_p:
            hits_p += 1
            print(f"program\t{os.path.basename(f)}\t{os.path.relpath(known_p[p], root)}")
        if t in known_t:
            hits_t += 1
            print(f"test\t{os.path.basename(f)}\t{os.path.relpath(known_t[t], root)}")
    print(f"# {total} generated files; {hits_p} equal to a litmus/ program up to renaming, {hits_t} equal with outcome; {hits_s} of the same shape (placement and opcode sequences, scopes and spellings dropped); litmus files read: {len(known_p)} distinct programs, {len(known_s)} shapes")


if __name__ == "__main__":
    main()
