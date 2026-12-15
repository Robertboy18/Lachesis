"""HWADD1's SASS check (README.md): usage sass.py listing.sass FUNCTION PTX_ADDS, or sass.py --selftest.

In FUNCTION's listing, every floating-point instruction reading a program value must be a plain FADD: no suffix at all
(so round-to-nearest, SASS's default, no .RZ, .RM or .RP, no .FTZ or .SAT), both sources plain registers (RZ, which
reads +0, allowed: c111's running sum starts at +0; no immediate or constant-bank operand, so nothing was folded into
it; no negation or absolute value), and no FFMA, FMUL, packed FADD2 or other float arithmetic beside it (nothing
contracted or paired). A float instruction whose every source is RZ or an immediate reads no program value: it moves a
constant, as MOV does (ptxas zeroes a register with `HFMA2 R, -RZ, RZ, 0, 0`), and is listed as `const`, neither an
add nor a failure; a constant-bank operand (a parameter) or a predicate is a program value. For the probe (PTX_ADDS 0)
the FADDs must equal its 64-bit global loads in number, one add per loaded pair whatever ptxas unrolls; for
c111-cumsum PTX_ADDS is its add.rn.f32 count in the PTX, and there must be at least that many FADDs (ptxas may unroll
or duplicate; the output comparison carries the arithmetic). Prints the FADDs and constants, then one verdict line
`sass_ok=0|1 ...`; exits 1 when not ok. `--selftest` checks the verdicts on hand-written listings: the zeroing idiom
passes, and a contracted FFMA, a modified or folded FADD and an HFMA2 on a register each fail.
"""
import re
import sys

INSN = re.compile(r"/\*([0-9a-f]{4,})\*/\s+(@!?U?P[0-9T]\s+)?([A-Z][A-Z0-9_.]*)\s*([^;]*);")
# Any float or half arithmetic opcode, packed (FADD2, FFMA2), immediate (FADD32I) and modified forms included.
FLOAT = re.compile(r"^(FADD|FFMA|FMUL|FMNMX|FSEL|FSET|FCHK|FRND|F2F|MUFU|HADD|HFMA|HMUL|HMNMX|DADD|DFMA|DMUL)")
REG = re.compile(r"^R([0-9]+|Z)$")  # a plain register (RZ reads +0): no immediate, constant, negation or absolute value
# A source reading no program value: RZ, however modified, or a numeric immediate.
NO_VALUE = re.compile(r"^-?\|?RZ\|?(\.[A-Z0-9_]+)?$|^[-+]?([0-9]+(\.[0-9]*)?([eE][-+]?[0-9]+)?|0x[0-9a-f]+|INF|QNAN|NAN)$")


def parse(lines, function):
    insns, inside = [], False
    for line in lines:
        if "Function :" in line:
            inside = line.split("Function :")[1].strip() == function
            continue
        m = INSN.search(line) if inside else None
        if m:
            insns.append((int(m.group(1), 16), (m.group(2) or "").strip(), m.group(3), m.group(4).strip()))
    return insns


def check(insns, function, ptx_adds):
    """The listing's lines and verdict line, and whether it is ok."""
    if not insns:
        return [f"sass_ok=0 no instructions for {function}"], False
    fadds, consts, bad, loads = [], [], [], 0
    for addr, pred, op, args in insns:
        if op.startswith("LDG") and ".64" in op:
            loads += 1
        if not FLOAT.match(op):
            continue
        sources = [a.strip().replace(".reuse", "") for a in args.split(",")[1:]]
        line = f"/*{addr:04x}*/ {pred} {op} {args}".replace("  ", " ")
        if op == "FADD" and len(sources) == 2 and all(REG.match(s) for s in sources):
            fadds.append(line)
        elif sources and all(NO_VALUE.match(s) for s in sources):
            consts.append(line)
        else:
            bad.append(line)
    out = [f"fadd {l}" for l in fadds] + [f"const {l}" for l in consts] + [f"not_plain {l}" for l in bad]
    want = loads if ptx_adds == 0 else ptx_adds
    ok = bool(not bad and fadds and (len(fadds) == want if ptx_adds == 0 else len(fadds) >= want))
    out.append(f"sass_ok={int(ok)} function={function} fadd={len(fadds)} const={len(consts)} not_plain={len(bad)} "
               f"ldg64={loads} expected_fadd={'' if ptx_adds == 0 else '>='}{want}")
    return out, ok


# c111's shape in small: a register zeroed by ptxas's idiom starts the sum, two plain FADDs follow (as in the B300's
# 13.3.73 and JIT listings, November 27). Each bent line replaces the second FADD and must fail the check.
BASE = ["        Function : f",
        "        /*0140*/                   HFMA2 R3, -RZ, RZ, 0, 0 ;",
        "        /*0150*/                   LDG.E.64 R4, desc[UR4][R8.64] ;",
        "        /*0160*/                   FADD R6, R3, R4 ;",
        "        /*0170*/                   FADD R7, R6.reuse, R5 ;"]
BENT = {"contracted FFMA": "FFMA R7, R6, R5, R4", "FADD.FTZ": "FADD.FTZ R7, R6, R5",
        "negated source": "FADD R7, R6, -R5", "immediate source": "FADD R7, R6, 1",
        "constant-bank source": "FADD R7, R6, c[0x0][0x384]", "HFMA2 on a register": "HFMA2 R7, R6, R5, 0, 0",
        "packed FADD2": "FADD2 R6, R4.F32, R5.F32", "FSEL on a predicate": "FSEL R7, RZ, 1, P0"}


def selftest():
    lines, ok = check(parse(BASE, "f"), "f", 2)
    good = ok and lines[-1].startswith("sass_ok=1") and " const=1 " in lines[-1]
    print(f"selftest zeroing idiom: {lines[-1]} ({'ok' if good else 'WRONG'})")
    const = BASE[:1] + ["        /*0140*/                   HFMA2 R3, -RZ, RZ, 1.875, 0 ;"] + BASE[2:]
    lines, ok = check(parse(const, "f"), "f", 2)
    good &= ok
    print(f"selftest constant move: {lines[-1]} ({'ok' if ok else 'WRONG'})")
    for name, insn in BENT.items():
        bent = BASE[:-1] + [f"        /*0170*/                   {insn} ;"]
        lines, ok = check(parse(bent, "f"), "f", 1)
        good &= not ok
        print(f"selftest {name}: {lines[-1]} ({'WRONG' if ok else 'caught'})")
    print(f"selftest {'passed' if good else 'FAILED'}")
    return 0 if good else 1


def main():
    if sys.argv[1:] == ["--selftest"]:
        sys.exit(selftest())
    path, function, ptx_adds = sys.argv[1], sys.argv[2], int(sys.argv[3])
    with open(path, encoding="utf-8", errors="replace") as f:
        lines, ok = check(parse(f, function), function, ptx_adds)
    print("\n".join(lines))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
