#!/bin/bash
# T1551: build test.cu with nvcc 13.3 and 12.9 for sm_103a and as compute_103a PTX (driver JIT), dump SASS (the JIT's
# through jitdump's cuLink of the same PTX), audit the arrives' scoreboards, run each build.
# Usage: run.sh <build dir> <launches per row>; outputs go to ./outputs. Run it on one GPU (CUDA_VISIBLE_DEVICES).
set -eu
here=$(cd "$(dirname "$0")" && pwd); B=$1; N=${2:-50}
mkdir -p "$B" "$here/outputs"
(
  ulimit -v 134217728
  for v in 13.3 12.9; do
    /usr/local/cuda-$v/bin/nvcc -O3 -arch=sm_103a -o "$B/test-$v" "$here/test.cu"
    /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test-$v" > "$B/test-$v.sass"
  done
  /usr/local/cuda-13.3/bin/nvcc -O3 -gencode arch=compute_103a,code=compute_103a -o "$B/test-jit" "$here/test.cu"
  /usr/local/cuda-13.3/bin/cuobjdump -ptx "$B/test-jit" | awk 'f||/^\.version/{f=1} f' > "$B/test-jit.ptx"
  /usr/local/cuda-13.3/bin/nvcc -O2 -o "$B/jitdump" "$here/jitdump.cu" -lcuda
)
"$B/jitdump" "$B/test-jit.ptx" "$B/test-jit.cubin"
(ulimit -v 134217728; /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test-jit.cubin" > "$B/test-jit.sass"
 python3 "$here/audit.py" "$B/test-13.3.sass" "$B/test-12.9.sass" "$B/test-jit.sass" > "$here/outputs/audit.txt")
{
  nvidia-smi --query-gpu=index,uuid,memory.used,utilization.gpu --format=csv,noheader
  for v in 13.3 12.9 jit; do timeout 900 "$B/test-$v" "build-$v" "$N"; done
  nvidia-smi --query-gpu=index,uuid,memory.used,utilization.gpu --format=csv,noheader
} | tee "$here/outputs/run.txt"
