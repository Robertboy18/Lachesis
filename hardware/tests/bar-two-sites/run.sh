#!/bin/bash
# run.sh build OUT | run OUT GPU [LAUNCHES] | hang OUT GPU
#   build: test.cu with nvcc/ptxas 13.3, 12.9, 13.0, 13.1, 13.2 for sm_$ARCH (default 103a, the B300; ARCH=90a for the
#          H200) and as compute_$ARCH PTX for the driver's JIT (JITNVCC's front end, default nvcc 13.3); OUT/test-<tool>.sass
#          per offline build, OUT/test-jit.ptx for the JIT build, nvcc lines in OUT/build.txt; OUT/audit.txt (audit.py).
#   run:   every question and cal_ row of every build (LAUNCHES per row, default 32), each build under a 900 s kill;
#          OUT/run-<tool>.txt. First the driver JIT's cubin and SASS of the same PTX (OUT/test-jit.sass, audited).
#   hang:  the hang_ calibrations (warp 0's lanes split across the two lines: hang or fault expected; first, with the
#          first build only, hang_watchdog, a sure hang), one launch per row and build, each under the program's 10 s watchdog and a 60 s kill, each followed by a vector-add sanity run and
#          nvidia-smi (OUT/hang-<tool>.txt). Run last.
set -u; MODE=$1; OUT=$2; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; cd "$OUT"
TOOLS=${TOOLS:-"13.3 12.9 13.0 13.1 13.2 jit"}
ARCH=${ARCH:-103a}
NVB=$(dirname "${JITNVCC:-/usr/local/cuda-13.3/bin/nvcc}")
export CUDA_MODULE_LOADING=EAGER
if [ "$MODE" = build ]; then
  for t in $TOOLS; do (
    if [ $t = jit ]; then nv=$NVB/nvcc; gc="-gencode arch=compute_$ARCH,code=compute_$ARCH"; else nv=/usr/local/cuda-$t/bin/nvcc; gc="-gencode arch=compute_$ARCH,code=sm_$ARCH"; fi
    { echo "== test $t: $nv -O3 -std=c++17 $gc"; $nv --version | tail -2; $nv -O3 -std=c++17 $gc -o test-$t "$D/test.cu" 2>&1 || echo "build test $t failed"; } > build-$t.txt
    [ $t != jit ] && $NVB/cuobjdump -sass test-$t > test-$t.sass 2>&1
    [ $t = jit ] && $NVB/cuobjdump -ptx test-$t > test-$t.ptx 2>&1
  ) & done; wait
  cat build-*.txt > build.txt; rm -f build-*.txt
  python3 "$D/audit.py" test-*.sass > audit.txt 2>&1; tail -1 audit.txt
elif [ "$MODE" = run ]; then
  G=$3; L=${4:-32}
  { env | grep -E "^(CUDA_VISIBLE_DEVICES|CUDA_DEVICE_ORDER|AGENT_BUS_ID)="; nvidia-smi -i $G --query-gpu=index,name,driver_version,memory.used,utilization.gpu --format=csv; } > gpu-$(date +%H%M%S).txt
  if [[ " $TOOLS " == *" jit "* && -s test-jit.ptx ]]; then
    sed -n '/^\.version/,$p' test-jit.ptx > jit-in.ptx
    $NVB/nvcc -O2 -o jitsass "$D/../peer-engine-cta-wait/jitsass.cpp" -lcuda 2>/dev/null
    CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G ./jitsass jit-in.ptx test-jit.cubin > jitsass.txt 2>&1 && $NVB/cuobjdump -sass test-jit.cubin > test-jit.sass
    python3 "$D/audit.py" test-*.sass > audit.txt 2>&1
  fi
  for t in $TOOLS; do
    [ -x test-$t ] || continue
    { date; CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 900 ./test-$t $L; echo "exit $?"; date; } > run-$t.txt 2>&1
  done
elif [ "$MODE" = hang ]; then
  G=$3
  for t in $TOOLS; do
    [ -x test-$t ] || continue
    rs="hang_lanes_far_w2_s hang_lanes_diamond_w2_s hang_lanes_guarded_w2_s"
    [ $t = "${TOOLS%% *}" ] && rs="hang_watchdog_w2_s $rs"   # the sure hang once, with the first build
    for r in $rs; do
      { date; CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 ./test-$t 1 $r; echo "exit $?"
        CUDA_DEVICE_ORDER=PCI_BUS_ID CUDA_VISIBLE_DEVICES=$G timeout 60 ./test-$t sanity; echo "sanity exit $?"
        nvidia-smi -i $G --query-gpu=index,memory.used,utilization.gpu --format=csv,noheader; date; } >> hang-$t.txt 2>&1
    done
  done
fi
