#!/usr/bin/env python3
"""Check the executed cubin's probe entry for the MMA and its Tensor Memory I/O."""

import re
import sys
from pathlib import Path

listing = Path(sys.argv[1]).read_text()
entries = re.split(r"^\s*Function\s*:\s*(\S+)\s*$", listing, flags=re.MULTILINE)
probe_entries = []
for name, body in zip(entries[1::2], entries[2::2]):
    instructions = re.findall(r"^\s*/\*[0-9a-f]+\*/\s*((?:@\S+\s+)?\w+[^;]*;)", body, re.MULTILINE)
    if name == "probe":
        probe_entries.append(instructions)
    elif not (
        name.startswith("__cuda_sm10x_tcgen05_guardrail_")
        and instructions
        and instructions[0].split()[0] == "BPT.TRAP"
    ):
        sys.exit(f"sass_check=FAIL unexpected entry {name}")
if len(probe_entries) != 1:
    sys.exit("sass_check=FAIL expected one probe entry")
instructions, = probe_entries
mma = [inst for inst in instructions if re.search(r"\bUTCHMMA\b", inst)]
if len(mma) != 1 or not re.search(r"\bUTCHMMA\s+gdesc\[.*?\],\s*gdesc\[.*?\].*idesc\[.*?\],\s*!?UP\d+\s*;", mma[0]):
    sys.exit("sass_check=FAIL expected one 1-CTA shared/shared UTCHMMA with runtime accumulate predicate")

for opcode, minimum in (("STTM", 2), ("UTCBAR", 1), ("LDTM", 2)):
    found = [inst for inst in instructions if re.search(r"\b" + opcode + r"\b", inst)]
    if len(found) < minimum:
        sys.exit(f"sass_check=FAIL {opcode} count {len(found)} < {minimum}")
    print(*found, sep="\n")
print(mma[0])
print("sass_check=PASS")
