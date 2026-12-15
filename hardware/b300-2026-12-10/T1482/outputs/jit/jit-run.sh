#!/usr/bin/env bash
# The driver's JIT: the offline 13.3 binaries rerun with CUDA_FORCE_PTX_JIT=1 (the runtime compiles the embedded PTX at
# load), and each embedded PTX compiled by jitsass (cuLink*) for its SASS.
set -u
H=<work>/hw; J=$H/run-jit
cd $J
for p in fca.sm_103a fca.sm_103 relay.sm_103a relay.sm_103; do
  $H/jit/jitsass $p.ptx $p.jit.cubin > $p.jit.log 2>&1; echo "jitsass $p rc=$?"
  /usr/local/cuda-13.3/bin/cuobjdump -sass $p.jit.cubin > $p.jit.sass
done
export CUDA_FORCE_PTX_JIT=1 CUDA_CACHE_DISABLE=1
for C in 2 4; do
  { date; CLUSTER=$C timeout 900 $H/run-fca-c2/13.3/test 100000 2; echo "exit=$?"; date; } > fca-c$C.out 2>&1
done
{ date; timeout 1200 $H/run-relay/13.3/test 4096 20; echo "exit=$?"; date; } > relay.out 2>&1
nvidia-smi --query-gpu=index,name,driver_version --format=csv,noheader > driver.txt
