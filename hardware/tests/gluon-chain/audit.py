#!/usr/bin/env python3
"""Read the Gluon entry in cuobjdump --dump-sass output."""

from pathlib import Path
import re
import sys

ENTRY = "blocked_matmul_kernel"
IDESC = "0x4110010"
INSTRUCTION = re.compile(r"^\s*/\*([\da-f]+)\*/\s*(@!?\w+\s+)?([\w.]+)\s*([^;]*);", re.I)
FUNCTION = re.compile(r"^\s*Function\s*:\s*(\S+)", re.M)


def audit(sass):
    functions = FUNCTION.split(sass)
    if functions.count(ENTRY) != 1:
        raise ValueError(f"expected exactly one Function : {ENTRY}")
    lines = functions[functions.index(ENTRY) + 1].splitlines()
    instructions = []
    for line in lines:
        match = INSTRUCTION.match(line)
        if match:
            addr, pred, op, args = match.groups()
            instructions.append((int(addr, 16), pred, op, tuple(x.strip() for x in args.split(","))))
    mma = [inst for inst in instructions if re.match(r"UTC[A-Z]+MMA", inst[2])]
    packed = [inst for inst in instructions if inst[2] in
              ("F2FP.F16.F32.PACK_AB", "F2FP.F16.F32.PACK_AB.RN")]
    loads = [inst for inst in instructions if inst[2].startswith("LDTM.")]
    branches = [(addr, int(args[-1], 16)) for addr, _, op, args in instructions
                if op.split(".")[0] == "BRA" and re.fullmatch(r"0x[0-9a-f]+", args[-1], re.I)]
    if len(mma) != 8:
        raise ValueError(f"found {len(mma)} tensor MMA sites, expected 8")
    if not loads or len(packed) != 16 or not mma[-1][0] < loads[0][0] < packed[0][0]:
        raise ValueError("expected eight MMAs followed by LDTM and 16 packed FP32-to-FP16 conversions")

    for stage, (addr, _, op, args) in enumerate(mma):
        enabled = stage != 0
        predicate = "UPT" if enabled else "!UPT"
        if (op != "UTCHMMA" or len(args) != 6 or
                not all(arg.startswith("gdesc[") for arg in args[:2]) or
                not all(arg.startswith("tmem[") for arg in args[2:4]) or
                args[-1] != predicate):
            raise ValueError(f"MMA {stage} at {addr:#x}: expected 1CTA/shared/shared with input-D={predicate}, got {op} {args}")
        reg = re.fullmatch(r"idesc\[(UR[0-9]+)\]", args[-2])
        if not reg:
            raise ValueError(f"MMA {stage} at {addr:#x}: unexpected instruction descriptor {args[-2]}")
        reg = reg[1]
        writes = [inst for inst in instructions if inst[0] < addr and inst[3][0] == reg]
        if not writes:
            raise ValueError(f"MMA {stage} at {addr:#x}: no preceding direct write to {reg}")
        at, pred, op, operands = writes[-1]
        if (pred or op != "UMOV" or len(operands) != 2 or
                not re.fullmatch(r"0x[\da-f]+", operands[1], re.I) or
                int(operands[1], 16) != int(IDESC, 16) or
                any(at < target <= addr for _, target in branches)):
            raise ValueError(f"MMA {stage} at {addr:#x}: cannot establish idesc 0x04110010 from {writes[-1]}")
        print(f"K={stage * 16:3d} pc={addr:#06x} F16 D={args[2]} "
              f"input_D={'on' if enabled else 'off'} idesc=0x04110010 (UMOV at {at:#x})")

    if len({x[3][2] for x in mma}) != 1:
        raise ValueError("the eight sites do not name the same Tensor Memory destination register")
    refill_backedges = [(pc, target) for pc, target in branches
                        if mma[3][0] < target <= mma[4][0] <= mma[-1][0] < pc < loads[0][0]]
    if not refill_backedges:
        raise ValueError("no refill back edge enclosing sites 4–7 after the four opening sites")
    for pc, target in refill_backedges:
        print(f"refill_backedge={pc:#x}->{target:#x}")
    print(f"tm_load_first={loads[0][0]:#x} packed_f16x2={len(packed)} "
          f"first={packed[0][0]:#x} last={packed[-1][0]:#x}")
    print("sass_check=PASS")


if __name__ == "__main__":
    try:
        if len(sys.argv) != 2:
            raise ValueError("usage: audit.py CUOBJDUMP_SASS")
        audit(Path(sys.argv[1]).read_text())
    except (OSError, ValueError) as exc:
        sys.exit(f"sass_check=FAIL {exc}")
