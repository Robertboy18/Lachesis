#!/bin/bash
# T1550: build test.ptx with ptxas 13.3 and 12.9 for sm_103a, dump SASS, run each build and the driver JIT of the PTX.
# Usage: run.sh <build dir> <launches>; outputs go to ./outputs.
set -eu
here=$(cd "$(dirname "$0")" && pwd); B=$1; N=${2:-100}
mkdir -p "$B" "$here/outputs"
/usr/local/cuda-13.3/bin/nvcc -O2 -o "$B/host" "$here/host.cu" -lcuda
for v in 13.3 12.9; do
  /usr/local/cuda-$v/bin/ptxas -arch=sm_103a -o "$B/test-$v.cubin" "$here/test.ptx"
  /usr/local/cuda-13.3/bin/cuobjdump -sass "$B/test-$v.cubin" > "$B/test-$v.sass"
done
for v in 13.3 12.9; do "$B/host" "$B/test-$v.cubin" "ptxas-$v" "$N"; done | tee "$here/outputs/run.txt"
"$B/host" "$here/test.ptx" "jit" "$N" | tee -a "$here/outputs/run.txt"
