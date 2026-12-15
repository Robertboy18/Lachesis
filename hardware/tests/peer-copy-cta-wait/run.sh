#!/bin/bash
# run.sh OUT GPU: builds test.cu with ptxas 13.3 and 12.9 for sm_103a and the driver JIT (compute_103a PTX), dumps the
# SASS, and runs every row under a 300 s kill on GPU GPU; outputs in OUT (run-<tool>.txt, test-<tool>.sass, build.txt).
set -u; OUT=$1; G=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p $OUT; cd $OUT
for t in 13.3 12.9 jit; do
  if [ $t = jit ]; then nv=/usr/local/cuda-13.3/bin/nvcc; gc="-gencode arch=compute_103a,code=compute_103a"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_103a,code=sm_103a"; fi
  echo "== $t: $nv -O3 $gc" >> build.txt
  $nv -O3 $gc -o test-$t $D/test.cu >> build.txt 2>&1 || { echo "build $t failed" >> build.txt; continue; }
  [ $t != jit ] && /usr/local/cuda-13.3/bin/cuobjdump -sass test-$t > test-$t.sass 2>&1
  for r in q qdef qg qt iss early cal rel; do
    n=100000; case $r in cal|rel) n=400000;; esac   # the calibration and its control at T114b's 400,000 messages a cluster
    CUDA_VISIBLE_DEVICES=$G timeout 300 ./test-$t $r $n >> run-$t.txt 2>&1 || echo "row $r exit $?" >> run-$t.txt
  done
done
