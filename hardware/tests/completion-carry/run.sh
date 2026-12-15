#!/usr/bin/env bash
# Build test.cu with each toolkit in CUDAS and run every row (or the row prefixes given) on the visible GPU.
#   CUDA_VISIBLE_DEVICES=<one GPU> OUT=<new absolute dir> [CUDAS="13.3 12.9"] [ITERS=50000] [LAUNCHES=2] [CLUSTER=2|4] run.sh [row-prefix ...]
# Each toolkit's PTX, cubin, SASS and output land in OUT/<version>/; the process is capped at TIMEOUT seconds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:?set OUT to a new absolute directory}
: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to one GPU chosen on the board}"
mkdir -p "$out"
for v in ${CUDAS:-13.3 12.9}; do
  CUDA_HOME=/usr/local/cuda-$v "$here/build.sh" "$out/$v"
  python3 "$here/audit.py" "$out/$v/test.sass" > "$out/$v/audit.txt" || echo "audit FAILED: see $out/$v/audit.txt"
  { date; nvidia-smi --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv,noheader; } > "$out/$v/run.out"
  rc=0
  nvidia-smi -i "$CUDA_VISIBLE_DEVICES" --query-gpu=timestamp,index,utilization.gpu,memory.used --format=csv,noheader -lms 200 > "$out/$v/gpu-samples.csv" 2>/dev/null &
  sampler=$!
  timeout --kill-after=5s "${TIMEOUT:-900}" "$out/$v/test" "${ITERS:-50000}" "${LAUNCHES:-2}" "$@" >> "$out/$v/run.out" 2>&1 || rc=$?
  kill "$sampler" 2>/dev/null || true
  { echo "exit=$rc"; date; nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader; } >> "$out/$v/run.out"
  cat "$out/$v/run.out"
done
