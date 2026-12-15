#!/bin/bash
# T1549: build test.cu with nvcc 13.3 and 12.9 for sm_103a and as compute_103a PTX (driver JIT), dump SASS, run each.
# Usage: run.sh <build dir> <launches per row>; outputs go to ./outputs.
set -eu
here=$(cd "$(dirname "$0")" && pwd); B=$1; N=${2:-50}
mkdir -p "$B" "$here/outputs"
for v in 13.3 12.9; do
  /usr/local/cuda-$v/bin/nvcc -O3 -arch=sm_103a -o "$B/test-$v" "$here/test.cu"
  /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test-$v" > "$B/test-$v.sass"
done
/usr/local/cuda-13.3/bin/nvcc -O3 -gencode arch=compute_103a,code=compute_103a -o "$B/test-jit" "$here/test.cu"
/usr/local/cuda-13.3/bin/cuobjdump -ptx "$B/test-jit" > "$B/test-jit.ptx"
for v in 13.3 12.9 jit; do timeout 900 "$B/test-$v" "build-$v" "$N"; done | tee "$here/outputs/run.txt"
