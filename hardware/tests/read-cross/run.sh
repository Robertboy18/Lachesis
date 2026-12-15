#!/bin/bash
# run.sh build OUT | run OUT GPU [LAUNCHES [ROWFILTER]]   (read-cross: sm_90a and later)
#   build: test.cu (tensor stores, binaries test-*) and test-b.cu (plain bulk stores, testb-*) with nvcc/ptxas 12.9, 13.0, 13.1, 13.2, 13.3 for sm_$ARCH (default 103a, the B300; ARCH=90a for the
#          H200) and as compute_$ARCH PTX for the driver's JIT (nvcc 13.3's front end, or JITNVCC's); OUT/test-<tool>.sass for each
#          offline build, OUT/test-jit.ptx for the JIT build, nvcc lines in OUT/build.txt. TOOLS overrides the list.
#   run:   every row (cal at D 0, 256 and 512, q, c70, ref, cal at D 768, 1024 and 1536) of every build on GPU GPU (a
#          PCI-ordered index), LAUNCHES launches per row (default 64), one process per build under a 300 s kill;
#          OUT/run-<tool>.txt (test.cu) and OUT/runb-<tool>.txt (test-b.cu, rows prefixed p); ROWFILTER (cal, q, c70 or ref) runs only that row. With jit in TOOLS, first the driver JIT's
#          cubin and SASS of the same PTX (OUT/test-jit.sass).
set -u; MODE=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; cd "$OUT"
TOOLS=${TOOLS:-"13.3 12.9 13.0 13.1 13.2 jit"}
ARCH=${ARCH:-103a}
NVB=$(dirname "${JITNVCC:-/usr/local/cuda-13.3/bin/nvcc}")   # the JIT build's nvcc, cuobjdump and jitsass compiler (JITNVCC overrides)
if [ "$MODE" = build ]; then
  for t in $TOOLS; do (
    if [ $t = jit ]; then nv=$NVB/nvcc; gc="-gencode arch=compute_$ARCH,code=compute_$ARCH"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_$ARCH,code=sm_$ARCH"; fi
    for p in test:test testb:test-b; do b=${p%:*}
      { echo "== $b $t: $nv -O3 $gc"; $nv --version | tail -2; $nv -O3 $gc -o $b-$t "$D/${p#*:}.cu" 2>&1 || echo "build $b $t failed"; } > build-$b-$t.txt
      [ $t != jit ] && $NVB/cuobjdump -sass $b-$t > $b-$t.sass 2>&1
      [ $t = jit ] && $NVB/cuobjdump -ptx $b-$t > $b-$t.ptx 2>&1
    done
  ) & done; wait
  cat build-*.txt > build.txt; rm -f build-*.txt
elif [ "$MODE" = run ]; then
  G=$3; L=${4:-64}; F=${5:-}
  { env | grep -E "^(CUDA_VISIBLE_DEVICES|CUDA_DEVICE_ORDER|AGENT_BUS_ID)="; nvidia-smi -i $G --query-gpu=index,uuid,name,driver_version,memory.used,utilization.gpu --format=csv; } > gpu-$(date +%H%M%S).txt
  if [[ " $TOOLS " == *" jit "* && -s test-jit.ptx ]]; then   # the driver JIT's SASS of the same PTX (jitsass.cpp of peer-engine-cta-wait)
    $NVB/nvcc -O2 -o jitsass "$D/../peer-engine-cta-wait/jitsass.cpp" -lcuda 2>/dev/null
    for b in test testb; do [ -s $b-jit.ptx ] || continue; sed -n '/^\.version/,$p' $b-jit.ptx > $b-jit-in.ptx
      CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G ./jitsass $b-jit-in.ptx $b-jit.cubin > jitsass-$b.txt 2>&1 && $NVB/cuobjdump -sass $b-jit.cubin > $b-jit.sass; done
  fi
  for t in $TOOLS; do for p in test:run testb:runb; do b=${p%:*}
    [ -x $b-$t ] || continue
    { date; for r in ${F:-all}; do
        CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 300 ./$b-$t $L $r; echo "exit $r $?"; done; date; } > ${p#*:}-$t.txt 2>&1
  done; done
fi
