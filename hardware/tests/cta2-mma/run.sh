#!/usr/bin/env bash
# Rebuild and rerun the paired-MMA layout probe (T1544). One GPU, taken through
# the agent-bus board. tcgen05 needs the accelerated virtual arch compute_103a.
#   OUT=<dir>  TOOLCHAIN=/usr/local/cuda-13.3  ./run.sh
# Writes $OUT/raw_m<m>.txt (per-cell dumps, by the binary) and $OUT/out_m<m>.txt
# (stdout, with the VERDICT line) for modes 0..11.
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${OUT:?set OUT to an output directory on scratch}"
TOOLCHAIN="${TOOLCHAIN:-/usr/local/cuda-13.3}"
ARCH="${ARCH:-compute_103a}"; CODE="${CODE:-sm_103a}"
mkdir -p "$OUT"; cd "$OUT"   # the binary writes raw_m<m>.txt to the cwd
"$TOOLCHAIN/bin/nvcc" -gencode arch=$ARCH,code=$CODE -o pair_mma_layout "$HERE/pair_mma_layout.cu"
"$TOOLCHAIN/bin/ptxas" --version | tail -2
for m in 0 1 2 3 4 5 6 7 8 9 10 11; do
  echo "=== mode $m ==="
  timeout 120 ./pair_mma_layout "$m" | tee "out_m${m}.txt"
  echo "exit ${PIPESTATUS[0]}" | tee -a "out_m${m}.txt"
done
echo "=== independent re-verify ==="
python3 -I "$HERE/verify.py" "$OUT"
