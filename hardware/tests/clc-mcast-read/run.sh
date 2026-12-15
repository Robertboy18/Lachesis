#!/bin/bash
# run.sh build OUT | run OUT GPU [LAUNCHES [ROWFILTER]]   (clc-mcast-read: sm_100 or later only)
#   build: test.cu with nvcc/ptxas 12.9, 13.0, 13.1, 13.2, 13.3 for sm_$ARCH (default 103a, the B300; ARCH=90a for the
#          H200) and as compute_$ARCH PTX for the driver's JIT (nvcc 13.3's front end, or JITNVCC's); OUT/test-<tool>.sass for each
#          offline build, OUT/test-jit.ptx for the JIT build, nvcc lines in OUT/build.txt. TOOLS overrides the list.
#   run:   every row of every build on GPU GPU (a PCI-ordered index), LAUNCHES launches per row and delay (default 24), each
#          build under a 1,200 s kill; OUT/run-<tool>.txt; ROWFILTER, a substring, runs only the rows naming it. With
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
    { date; CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 1200 ./test-$t $L $F; echo "exit $?"; date; } > run-$t.txt 2>&1
  done
fi
