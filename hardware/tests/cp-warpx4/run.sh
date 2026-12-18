#!/usr/bin/env bash
# Build and run the tcgen05.cp .32x128b.warpx4 placement test (README.md) on the one GPU the caller makes visible:
#   CUDA_VISIBLE_DEVICES=<the B300 the board gives you> hardware/tests/cp-warpx4/run.sh <output directory outside the repository>
# Each toolchain in TOOLCHAINS (default: CUDA 13.3, then 12.9) is built and run in turn into OUT/<ptxas version>/:
# the binary, toolchain.txt, cpwarpx4.sass (cuobjdump -sass of the binary that ran) and <mode>.out per mode.
# One mode per process, each capped at 60 s, so a fault in one cannot spoil another.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd -P)"
OUT="${1:?usage: run.sh <output directory outside the repository>}"
: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to the one GPU the board gives you; run.sh chooses none}"
REPO="$(cd "$(git -C "$HERE" rev-parse --show-toplevel 2>/dev/null || echo "$HERE")" && pwd -P)"
OUTP="$(realpath -m "$OUT")"
case "$OUTP/" in "$REPO"/*) echo "run.sh: $OUT is inside the repository; give a scratch directory" >&2; exit 2;; esac
mkdir -p "$OUTP"; OUT="$OUTP"
MODES="g2-dg-r0 g2-dg-r1 g2-fi-r0 g2-fi-r1 g1-dg g1-fi"
for TC in ${TOOLCHAINS:-/usr/local/cuda-13.3 /usr/local/cuda-12.9}; do
  V="$("$TC/bin/ptxas" --version | sed -n 's/.*, V\([0-9.]*\)$/\1/p')"
  D="$OUT/${V:?cannot read the ptxas version of $TC}"; mkdir -p "$D"
  "$TC/bin/ptxas" --version > "$D/toolchain.txt"
  ( ulimit -v 134217728
    "$TC/bin/nvcc" -O3 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$D/cpwarpx4" "$HERE/test.cu" )
  "$TC/bin/cuobjdump" -sass "$D/cpwarpx4" > "$D/cpwarpx4.sass"
  grep -q 'UTCCP.T.S.2CTA.4x32dp128bit' "$D/cpwarpx4.sass" && grep -q 'UTCCP.T.S.4x32dp128bit' "$D/cpwarpx4.sass" \
    || { echo "run.sh: $D/cpwarpx4.sass lacks a copy (UTCCP) of either kernel" >&2; exit 3; }
  for m in $MODES; do
    rc=0; timeout 60 "$D/cpwarpx4" "$m" > "$D/$m.out" 2>&1 || rc=$?
    echo "exit $rc" >> "$D/$m.out"
    grep '^VERDICT' "$D/$m.out" | sed "s/^/$V /" || echo "$V VERDICT $m FAIL [no verdict; exit $rc; see $D/$m.out]"
  done
done
