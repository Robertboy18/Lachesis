#!/bin/bash
# Build test.cu with nvcc 13.3 and 12.9 for sm_103a, dump SASS, audit the hand-back arrives and the leader's MMAs, run
# each build. Usage: run.sh <build dir> <launches per mode>; outputs go to ./outputs. Run it on one GPU (CUDA_VISIBLE_DEVICES).
set -eu
here=$(cd "$(dirname "$0")" && pwd); B=$1; N=${2:-12}
mkdir -p "$B" "$here/outputs"
(
  ulimit -v 134217728
  for v in 13.3 12.9; do
    /usr/local/cuda-$v/bin/nvcc -O3 -gencode arch=compute_103a,code=sm_103a -o "$B/test-$v" "$here/test.cu"
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test-$v" > "$B/test-$v.sass"
  done
  python3 -I -B "$here/audit.py" "$B/test-13.3.sass" "$B/test-12.9.sass" > "$here/outputs/audit.txt"
)
{
  nvidia-smi --query-gpu=index,uuid,memory.used,utilization.gpu --format=csv,noheader
  for v in 13.3 12.9; do timeout 900 "$B/test-$v" "build-$v" "$N"; done
  nvidia-smi --query-gpu=index,uuid,memory.used,utilization.gpu --format=csv,noheader
} | tee "$here/outputs/run.txt"
