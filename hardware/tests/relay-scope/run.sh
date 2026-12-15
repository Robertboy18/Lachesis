#!/usr/bin/env bash
# relay-scope (T1482). Build test.cu with each toolkit in CUDAS and run every row (or the rows the arguments select: a prefix, or prefix*suffix) on the visible GPU.
#   CUDA_VISIBLE_DEVICES=<one GPU> OUT=<new absolute dir> [CUDAS="13.3 13.2 13.1 13.0 12.9"] [TRIALS=4096] [LAUNCHES=4] run.sh [row-prefix or prefix*suffix ...]
# Each toolkit's PTX, cubin, SASS and output land in OUT/<version>/; the process is capped at TIMEOUT seconds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:?set OUT to a new absolute directory}
: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to one GPU chosen on the board}"
mkdir -p "$out"
for v in ${CUDAS:-13.3 13.2 13.1 13.0 12.9}; do
  [[ -x $out/$v/test ]] || CUDA_HOME=/usr/local/cuda-$v "$here/build.sh" "$out/$v"
  { date; nvidia-smi --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv,noheader; } > "$out/$v/run.out"
  rc=0
  timeout --kill-after=5s "${TIMEOUT:-900}" "$out/$v/test" "${TRIALS:-4096}" "${LAUNCHES:-4}" "$@" >> "$out/$v/run.out" 2>&1 || rc=$?
  { echo "exit=$rc"; date; nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader; } >> "$out/$v/run.out"
  cat "$out/$v/run.out"
done
