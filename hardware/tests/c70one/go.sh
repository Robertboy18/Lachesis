#!/bin/bash
# C70ONE: compile c70's one-block production form and its one-block mini twin.
# This is compile-only: it does not select, reserve, or touch a GPU.
set -euo pipefail

cd "$(dirname "$0")"
H=$PWD
REPO=$(cd "$H/../../.." && pwd)
TWINS=$REPO/hardware/tests/minitwins
OUT=${OUT:-$H/out}
B=$OUT/build
CUDA13=${CUDA13:-/usr/local/cuda-13.0}
NVCC=${NVCC:-$CUDA13/bin/nvcc}
TAR=$TWINS/cutlass-91843b7-include.tar.xz
TAR_SHA=6be8133446a2b8d457b430508879df8b10e38d30f94e028b79d91dec6d73a8a2

mkdir -p "$B"
exec > "$OUT/go.log" 2>&1

die() {
  echo "C70ONE: $*" >&2
  exit 1
}

[ -x "$NVCC" ] || die "nvcc not found or not executable: $NVCC"
[ -f "$TAR" ] || die "CUTLASS include archive not found: $TAR"
[ -f "$TWINS/tu/c70-blackwell-gemm.cu" ] || die "one-block mini twin source not found"

printf '%s  %s\n' "$TAR_SHA" "$TAR" | sha256sum -c - || die 'CUTLASS include archive hash mismatch'
tar -xJf "$TAR" -C "$B" || die 'CUTLASS headers did not unpack'
I=$B/cutlass/include

python3 - "$TWINS/tu/c70-blackwell-gemm.cu" "$B/c70-oneblock.cu" <<'PY'
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()
if not re.search(r"^using MmaTileShape_MNK = Shape<_128,_16,_64>;\s*$", source, re.MULTILINE):
    raise SystemExit("mini twin is not the expected 128x16x64 one-block source")
if not re.search(r"^using ClusterShape_MNK = Shape<_1,_1,_1>;\s*$", source, re.MULTILINE):
    raise SystemExit("mini twin is not the expected 1x1x1 source")
if not re.search(r"^using CollectiveMainloop = Restage_t<BuiltMainloop, 2, 2, 2>;\s*$", source, re.MULTILINE):
    raise SystemExit("mini twin does not use its expected 2/2/2 ring depths")

production = re.sub(r"^using MmaTileShape_MNK = Shape<_128,_16,_64>;\s*$", "using MmaTileShape_MNK = Shape<_128,_128,_64>;", source, count=1, flags=re.MULTILINE)
production = re.sub(r"^using CollectiveMainloop = Restage_t<BuiltMainloop, 2, 2, 2>;\s*$", "using CollectiveMainloop = Restage_t<BuiltMainloop, 6, 2, 4>;", production, count=1, flags=re.MULTILINE)
if not re.search(r"^using MmaTileShape_MNK = Shape<_128,_128,_64>;\s*$", production, re.MULTILINE) or not re.search(r"^using CollectiveMainloop = Restage_t<BuiltMainloop, 6, 2, 4>;\s*$", production, re.MULTILINE):
    raise SystemExit("production one-block substitutions were not exact")
Path(sys.argv[2]).write_text(production)
PY

FLAGS=(-ptx -arch=sm_103a -std=c++17 -O3 -DNDEBUG --expt-relaxed-constexpr -I"$I" -I"$TWINS")

compile_ptx() {
  local name=$1 source=$2 output=$3
  echo "== compile $name"
  "$NVCC" "${FLAGS[@]}" "$source" -o "$output" > "$B/build-$name.log" 2>&1 || {
    echo "PTX build failed: $name"
    tail -30 "$B/build-$name.log"
    exit 1
  }
}

compile_ptx c70-oneblock "$B/c70-oneblock.cu" "$B/c70-oneblock.raw.ptx"
compile_ptx c70-minitwin "$TWINS/tu/c70-blackwell-gemm.cu" "$B/c70-minitwin.raw.ptx"

python3 - "$B/c70-oneblock.raw.ptx" "$OUT/c70-oneblock.ptx" "$B/c70-minitwin.raw.ptx" "$OUT/c70-minitwin.ptx" <<'PY'
from pathlib import Path
import re
import sys

expect = re.compile(r"^(?P<indent>\s*)mbarrier\.expect_tx\.shared::cta\.b64\s+\[(?P<bar>%r\d+)\],\s+%r\d+;\s*$")
expect_any = re.compile(r"mbarrier\.expect_tx\.shared::cta\.b64\s+\[(?P<bar>%r\d+)\],\s+%r\d+;")
wait = re.compile(r"mbarrier\.try_wait\.parity\.shared::cta\.b64\s+P1,\s+\[(?P<bar>%r\d+)\],\s+(?P<parity>%r\d+),")
reacquire = re.compile(
    r"mbarrier\.try_wait\.parity\.acquire\.cta\.shared::cta\.b64\s+%rq,\s+"
    r"\[(?P<full>%r\d+)\],\s+(?P<parity>%r\d+);.*\}\s+"
    r"mbarrier\.expect_tx\.shared::cta\.b64\s+\[(?P<refill>%r\d+)\],"
)


def rewrite(raw_path, out_path):
    raw = Path(raw_path).read_text()
    if "mbarrier.try_wait.parity.acquire.cta.shared::cta.b64" in raw:
        raise SystemExit(f"{raw_path} already contains E-reacquire spelling")
    lines = raw.splitlines(keepends=True)
    rewritten = []
    last_wait = None
    sites = []

    for line_number, line in enumerate(lines, 1):
        match = wait.search(line)
        if match:
            last_wait = (line_number, match.group("parity"))
        target = expect.match(line.rstrip("\n"))
        if not target:
            rewritten.append(line)
            continue
        if last_wait is None or line_number - last_wait[0] > 64:
            raise SystemExit(f"{raw_path}:{line_number}: refill has no nearby EMPTY wait parity")
        sites.append((line_number, last_wait[0], target.group("bar"), last_wait[1]))
        indent = target.group("indent")
        instruction = line.rstrip("\n")[len(indent):]
        label = f"RQ_C70_{len(sites)}"
        rewritten.append(
            f"{indent}{{ .reg .pred %rq; {label}: "
            f"mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %rq, "
            f"[{target.group('bar')}], {last_wait[1]}; @!%rq bra {label}; }} {instruction}\n"
        )

    if not sites:
        raise SystemExit(f"{raw_path}: no TMA refill sites found")
    Path(out_path).write_text("".join(rewritten))
    print(f"{Path(raw_path).name}: {len(sites)} refills")
    print("  " + ", ".join(f"refill {refill} after EMPTY {empty}" for refill, empty, _, _ in sites))


def check_output(path):
    lines = Path(path).read_text().splitlines()
    last_wait = None
    refills = 0
    reacquires = 0
    for line_number, line in enumerate(lines, 1):
        match = wait.search(line)
        if match:
            last_wait = (line_number, match.group("parity"))
        target = expect_any.search(line)
        if target:
            refills += 1
            if last_wait is None or line_number - last_wait[0] > 64:
                raise SystemExit(f"{path}:{line_number}: refill lost its EMPTY wait")
            match = reacquire.search(line)
            if not match:
                raise SystemExit(f"{path}:{line_number}: refill has no inline E-reacquire")
            if match.group("full") != target.group("bar"):
                raise SystemExit(f"{path}:{line_number}: reacquire does not use refill FULL barrier")
            if match.group("parity") != last_wait[1]:
                raise SystemExit(f"{path}:{line_number}: reacquire does not use EMPTY parity")
            reacquires += 1
    if refills == 0 or refills != reacquires:
        raise SystemExit(f"{path}: {refills} refills but {reacquires} reacquires")
    print(f"{Path(path).name}: checked {refills} refills and {reacquires} reacquires")


for raw_path, out_path in ((sys.argv[1], sys.argv[2]), (sys.argv[3], sys.argv[4])):
    rewrite(raw_path, out_path)
    check_output(out_path)
PY

check_source() {
  local source=$1
  grep -qF 'Shape<_1,_1,_1>' "$source" || die "$source is not a 1x1x1 source"
  grep -qF 'TmaWarpSpecialized1Sm' "$source" || die "$source is not a 1SM epilogue source"
  grep -qF 'KernelTmaWarpSpecialized1SmSm100' "$source" || die "$source is not a 1SM mainloop source"
}

check_ptx() {
  local name=$1 file=$2 mainloop=$3
  echo "== check $name"
  grep -qF '.version 9.0' "$file" || die "$name PTX has no PTX 9.0 header"
  grep -qF '.target sm_103a' "$file" || die "$name PTX has no sm_103a target"
  grep -qF "$mainloop" "$file" || die "$name PTX has the wrong mainloop"
  grep -Eq 'MainloopSm100TmaUmmaWarpSpecializedILi[0-9]+ELi[0-9]+ELi[0-9]+ENS5_IJNS4_1CILi1EEESB_SB_EEENS_4arch' "$file" || die "$name PTX does not encode a 1x1x1 cluster"
  if grep -qF '.cta_group::2' "$file" || grep -qF 'SM100_TMA_2SM' "$file" || grep -qF 'TmaWarpSpecialized2Sm' "$file" || grep -qF 'KernelTmaWarpSpecialized2SmSm100' "$file" || grep -qF 'SM100_MMA_F16BF16_2x1SM_SS' "$file"; then
    die "$name PTX contains a cluster or MMA dimension above one"
  fi
}

check_source "$B/c70-oneblock.cu"
check_source "$TWINS/tu/c70-blackwell-gemm.cu"
check_ptx c70-oneblock "$OUT/c70-oneblock.ptx" 'MainloopSm100TmaUmmaWarpSpecializedILi6ELi2ELi4E'
check_ptx c70-minitwin "$OUT/c70-minitwin.ptx" 'MainloopSm100TmaUmmaWarpSpecializedILi2ELi2ELi2E'

for file in "$OUT/c70-oneblock.ptx" "$OUT/c70-minitwin.ptx"; do
  expect_count=$(grep -cF 'mbarrier.expect_tx.shared::cta.b64' "$file")
  reacquire_count=$(grep -cF 'mbarrier.try_wait.parity.acquire.cta.shared::cta.b64' "$file")
  [ "$expect_count" -gt 0 ] || die "$file has no TMA refill sites"
  [ "$expect_count" -eq "$reacquire_count" ] || die "$file has $expect_count refills but $reacquire_count E-reacquires"
done

(cd "$OUT" && sha256sum c70-oneblock.ptx c70-minitwin.ptx > sha256.txt && sha256sum -c sha256.txt)
echo "== done $(date); PTX and manifest are in $OUT"
