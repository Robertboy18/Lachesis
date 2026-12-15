#!/usr/bin/env bash
# T1463's run.sh (commit-release) with EXTRA flags added to NVFLAGS (EXTRA=-DVCTA: the peer waits .acquire.cta).
# Build test.cu with each toolkit in CUDAS and each pad count in PADS, audit the SASS, and run every row (or the row prefixes given) on the visible GPU.
#   CUDA_VISIBLE_DEVICES=<one GPU> OUT=<new absolute dir> [CUDAS="13.3 12.9"] [PADS="8"] [FLOODS="0 2"] [ITERS=20000] [LAUNCHES=4] run.sh [row-prefix ...]
# Each build's PTX, cubin, SASS, audit and output land in OUT/<version>-p<pads>-f<flood>/; the process is capped at TIMEOUT seconds.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
out=${OUT:?set OUT to a new absolute directory}
: "${CUDA_VISIBLE_DEVICES:?set CUDA_VISIBLE_DEVICES to one GPU chosen on the board}"
mkdir -p "$out"
for v in ${CUDAS:-13.3 12.9}; do
 for p in ${PADS:-8}; do
 for fl in ${FLOODS:-0 2}; do
  d="$out/$v-p$p-f$fl"
  CUDA_HOME=/usr/local/cuda-$v NVFLAGS="-DNPADS=$p -DFLOOD=$fl ${EXTRA:-}" "$here/build.sh" "$d"
  python3 "$here/audit.py" "$d/test.sass" "$p" "$fl" > "$d/audit.txt" || echo "audit FAILED: see $d/audit.txt"
  { date; nvidia-smi --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv,noheader; } > "$d/run.out"
  rc=0
  nvidia-smi -i "$CUDA_VISIBLE_DEVICES" --query-gpu=timestamp,index,utilization.gpu,memory.used --format=csv,noheader -lms 500 > "$d/gpu-samples.csv" 2>/dev/null &
  sampler=$!
  timeout --kill-after=5s "${TIMEOUT:-900}" "$d/test" "${ITERS:-20000}" "${LAUNCHES:-4}" "$@" >> "$d/run.out" 2>&1 || rc=$?
  kill "$sampler" 2>/dev/null || true
  { echo "exit=$rc"; date; nvidia-smi --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader; } >> "$d/run.out"
  grep -E "^ROW|exit=" "$d/run.out" | cut -c1-200
 done
 done
done
