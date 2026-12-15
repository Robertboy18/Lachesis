#!/bin/bash
# run.sh build OUT | run OUT GPU [LAUNCHES [ROWFILTER]]   (init-bulk: sm_90a and later)
#   build: test.cu with nvcc/ptxas 12.9, 13.0, 13.1, 13.2, 13.3 for sm_$ARCH (default 103a, the B300; ARCH=90a for the
#          H200) and as compute_$ARCH PTX for the driver's JIT (nvcc 13.3's front end, or JITNVCC's); OUT/test-<tool>.sass for each
#          offline build, OUT/test-jit.ptx for the JIT build, nvcc lines in OUT/build.txt. TOOLS overrides the list.
#   run:   every row of every build on GPU GPU (a PCI-ordered index), LAUNCHES launches per row (default 16), each
#          row in its own process under a 300 s kill, the noinit calibrations at CALL launches (default 4: at 256 every one
#          faulted the launch, cudaErrorLaunchFailure); OUT/run-<tool>.txt; ROWFILTER, a row name, runs only that row. With
#          jit in TOOLS, first the driver JIT's cubin and SASS of the same PTX (OUT/test-jit.sass), for audit.py.
set -u; MODE=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; cd "$OUT"
TOOLS=${TOOLS:-"13.3 12.9 13.0 13.1 13.2 jit"}
ARCH=${ARCH:-103a}
NVB=$(dirname "${JITNVCC:-/usr/local/cuda-13.3/bin/nvcc}")   # the JIT build's nvcc, cuobjdump and jitsass compiler (JITNVCC overrides)
if [ "$MODE" = build ]; then
  for t in $TOOLS; do (
    if [ $t = jit ]; then nv=$NVB/nvcc; gc="-gencode arch=compute_$ARCH,code=compute_$ARCH"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_$ARCH,code=sm_$ARCH"; fi
    { echo "== test $t: $nv -O3 $gc"; $nv --version | tail -2; $nv -O3 $gc -o test-$t "$D/test.cu" 2>&1 || echo "build test $t failed"; } > build-$t.txt
    [ $t != jit ] && $NVB/cuobjdump -sass test-$t > test-$t.sass 2>&1
    [ $t = jit ] && $NVB/cuobjdump -ptx test-$t > test-$t.ptx 2>&1
  ) & done; wait
  cat build-*.txt > build.txt; rm -f build-*.txt
elif [ "$MODE" = run ]; then
  G=$3; L=${4:-64}; F=${5:-}
  { env | grep -E "^(CUDA_VISIBLE_DEVICES|CUDA_DEVICE_ORDER|AGENT_BUS_ID)="; nvidia-smi -i $G --query-gpu=index,uuid,name,driver_version,memory.used,utilization.gpu --format=csv; } > gpu-$(date +%H%M%S).txt
  if [[ " $TOOLS " == *" jit "* && -s test-jit.ptx ]]; then   # the driver JIT's SASS of the same PTX (jitsass.cpp of peer-engine-cta-wait)
    sed -n '/^\.version/,$p' test-jit.ptx > jit-in.ptx
    $NVB/nvcc -O2 -o jitsass "$D/../peer-engine-cta-wait/jitsass.cpp" -lcuda 2>/dev/null
    CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G ./jitsass jit-in.ptx test-jit.cubin > jitsass.txt 2>&1 && $NVB/cuobjdump -sass test-jit.cubin > test-jit.sass
  fi
  for t in $TOOLS; do
    [ -x test-$t ] || continue
    { date; for r in ${F:-same_q0 same_noinit_q0 same_q64 same_noinit_q64 other_q0 other_noinit_q0 other_q64 other_noinit_q64}; do
        CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 300 ./test-$t $([[ $r == *noinit* ]] && echo ${CALL:-4} || echo $L) $r; echo "exit $r $?"; done; date; } > run-$t.txt 2>&1
  done
fi
