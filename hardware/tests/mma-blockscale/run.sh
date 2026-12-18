#!/usr/bin/env bash
# Build test.cu with ptxas 13.3 and 12.9, keep each build's SASS, and run every configuration (sweep, then arithmetic).
#   CUDA_VISIBLE_DEVICES=<one GPU taken through the agent-bus board> ./run.sh <output directory on scratch> [what [cfg ...]]
# The caller chooses the GPU. Each build directory gets test, build.txt, test.sass, sass-excerpt.txt, out.txt and
# raw_map.txt (one line per scale byte that changed D in the sweep).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
OUT="${1:?usage: run.sh OUT [what [cfg ...]]}"; shift
[[ -e "$OUT" ]] && { echo "OUT exists; give a new directory" >&2; exit 2; }
mkdir -p "$OUT"
for v in 13.3 12.9; do
  B="$OUT/build-$v"; mkdir -p "$B"
  ( ulimit -v 134217728
    "/usr/local/cuda-$v/bin/nvcc" -O2 -std=c++17 -gencode arch=compute_103a,code=sm_103a -o "$B/test" "$HERE/test.cu" > "$B/build.txt" 2>&1
    "/usr/local/cuda-$v/bin/ptxas" --version | tail -1 >> "$B/build.txt"
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test" > "$B/test.sass"
    grep -E "Function|UTC[A-Z]*MMA|UTCCP|UTCBAR" "$B/test.sass" | sed 's/  */ /g' > "$B/sass-excerpt.txt" )
  ( cd "$B" && { timeout 1800 ./test "$@" > out.txt 2>&1; echo "exit $?" >> out.txt; } )
  grep -E "^(DEVICE|PREDICTOR|SWEEP|PLACEMENT|MAP|ARITH_TOTAL|CP_ROUTE|PAIR_VS_1CTA_TOTAL|EDGE|VERDICT|TIMEOUT|CUDA_ERROR|exit)" "$B/out.txt" | sed "s/^/[$v] /"
done
